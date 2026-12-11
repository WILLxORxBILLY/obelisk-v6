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


def _first_in_queue(qdir, my_ticket):
    try:
        entries = sorted(os.listdir(qdir))
    except OSError:
        return True
    for name in entries:
        parts = name.rsplit("-", 1)
        if len(parts) == 2 and parts[1].isdigit() and not _alive(int(parts[1])):
            try:
                os.unlink(os.path.join(qdir, name))
            except OSError:
                pass
            continue
        return name == my_ticket
    return True


@contextlib.contextmanager
def held(what):
    if os.environ.get("OBELISK_CHECK_LOCK_HELD") == "1":
        yield
        return
    lock = _lock_dir()
    common = os.path.dirname(lock)
    push_lock = os.path.join(common, "obelisk-push.lock")
    qdir = os.path.join(common, "obelisk-check.queue")
    os.makedirs(qdir, exist_ok=True)
    ticket = f"{time.time_ns():020d}-{os.getpid()}"
    ticket_path = os.path.join(qdir, ticket)
    with open(ticket_path, "w") as f:
        f.write(f"{os.getpid()} {os.getcwd()}\n")
    said = False
    acquired = False
    try:
        while True:
            # A push that is waiting for the build lock goes first: landings and other checks yield
            # to it, so a queue of landings cannot starve the one step that reaches main.
            if os.environ.get("OBELISK_PUSHING") != "1" and _push_waiting(push_lock):
                if not said:
                    print(f"{what}: a push is waiting for the build lock; letting it go first", flush=True)
                    said = True
                time.sleep(5)
                continue
            if os.environ.get("OBELISK_PUSHING") != "1" and not _first_in_queue(qdir, ticket):
                if not said:
                    print(f"{what}: queued in FIFO order behind earlier build-lock waiter(s)", flush=True)
                    said = True
                time.sleep(5)
                continue
            try:
                os.mkdir(lock)
                acquired = True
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
                time.sleep(5)
    finally:
        try:
            os.unlink(ticket_path)
        except OSError:
            pass
    if acquired:
        with open(os.path.join(lock, "owner"), "w") as f:
            f.write(f"{os.getpid()} {os.getcwd()}\n")
        os.environ["OBELISK_CHECK_LOCK_HELD"] = "1"
        try:
            yield
        finally:
            os.environ.pop("OBELISK_CHECK_LOCK_HELD", None)
            subprocess.run(["rm", "-rf", lock])
