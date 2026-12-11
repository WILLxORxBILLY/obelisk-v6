"""One Lean build at a time on this machine.

The same lock as tools/check.sh: a directory `obelisk-check.lock` in the git common dir, with
an `owner` file holding "<pid> <cwd>". A holder that has died is cleared. A process that
already holds it (OBELISK_CHECK_LOCK_HELD=1, set for its children) does not take it again, so
a full check started from inside a landing, or a landing from inside a check, does not wait
on itself.
"""
import contextlib
import os
import subprocess
import time

from . import config


def _lock_dir():
    common = subprocess.run(
        ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
        cwd=str(config.REPO), capture_output=True, text=True, check=True).stdout.strip()
    return os.path.join(common, "obelisk-check.lock")


def _alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def _push_waiting(push_lock):
    try:
        with open(os.path.join(push_lock, "owner")) as f:
            pid = f.read().split(" ", 1)[0]
    except OSError:
        return False
    if not pid.isdigit() or not _alive(int(pid)):
        return False
    # The push's own descendants (its check, a landing it runs) never wait on it.
    a = os.getpid()
    while a > 1:
        if a == int(pid):
            return False
        r = subprocess.run(["ps", "-o", "ppid=", "-p", str(a)], capture_output=True, text=True)
        try:
            a = int(r.stdout.strip())
        except ValueError:
            break
    return True


@contextlib.contextmanager
def held(what):
    if os.environ.get("OBELISK_CHECK_LOCK_HELD") == "1":
        yield
        return
    lock = _lock_dir()
    said = False
    push_lock = os.path.join(os.path.dirname(lock), "obelisk-push.lock")
    while True:
        # A push that is waiting for the build lock goes first: landings and other checks yield
        # to it, so a queue of landings cannot starve the one step that reaches main.
        if os.environ.get("OBELISK_PUSHING") != "1" and _push_waiting(push_lock):
            if not said:
                print(f"{what}: a push is waiting for the build lock; letting it go first", flush=True)
                said = True
            time.sleep(15)
            continue
        try:
            os.mkdir(lock)
            break
        except FileExistsError:
            try:
                with open(os.path.join(lock, "owner")) as f:
                    owner = f.read().strip()
            except OSError:
                owner = ""
            pid = owner.split(" ", 1)[0]
            if pid.isdigit() and not _alive(int(pid)):
                subprocess.run(["rm", "-rf", lock])
                continue
            if not said:
                print(f"{what}: another Lean build or full check is running ({owner}); waiting for it",
                      flush=True)
                said = True
            time.sleep(15)
    with open(os.path.join(lock, "owner"), "w") as f:
        f.write(f"{os.getpid()} {os.getcwd()}\n")
    os.environ["OBELISK_CHECK_LOCK_HELD"] = "1"
    try:
        yield
    finally:
        os.environ.pop("OBELISK_CHECK_LOCK_HELD", None)
        subprocess.run(["rm", "-rf", lock])
