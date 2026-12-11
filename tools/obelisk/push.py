"""python3 -m tools.obelisk push [--allow-delete <path> ...] [--dry-run]

Push the current branch's commits to `main`, only if doing so cannot drop someone else's work.

It refuses unless all of these hold:
  1. the working tree is clean;
  2. after a fresh fetch, HEAD is a descendant of `origin/main` (a real rebase, so every commit on
     `main` is in HEAD's history);
  3. every file tracked on `origin/main` is still tracked in HEAD, apart from paths named with
     `--allow-delete` (a deletion has to be said out loud). A file that sat at a place that moved
     into the core package counts as kept when HEAD tracks it at its new place
     (`config.moved_path`: `Obelisk/X.lean` is now `core/Obelisk/X.lean`);
  4. the last full check passed on exactly this commit (`tools/check.sh` writes the stamp). If it
     has not, push runs the full check itself first, so a landing can go straight from `land` and a
     commit to `push`: one full check per landing.

Then it pushes HEAD to `main` as a fast-forward. It never forces.

One landing at a time. The command holds a lock shared by every worktree of this repository while it
works, so two sessions cannot race each other to `main`. If `main` has moved, it does the catching up
itself under the lock: rebase onto `origin/main`, move any file that arrived at a place that has
moved (`python3 -m tools.obelisk port`), write `WALL.md` again, run the full check on the result,
push. Guard files and the root import files merge by union (`.gitattributes`), since both
sides only add lines. A conflict anywhere else stops it, with the rebase undone.

Why: on 9 December 2026 a commit built with `git reset --soft origin/main` was pushed after `main`
had moved. Its tree came from the older state, so it silently removed three files another session had
just landed. Check 2 alone would not have caught that (the commit was a descendant); check 3 does.
"""
import os, pathlib, shutil, subprocess, sys, time

from . import config

REPO = pathlib.Path(__file__).resolve().parents[2]
STAMP = REPO / ".lake" / "obelisk-check-passed"


def git(*args, check=True):
    r = subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise SystemExit(f"push: git {' '.join(args)} failed: {r.stderr.strip()}")
    return r.stdout.strip()


def tracked(rev):
    return set(git("ls-tree", "-r", "--name-only", rev).splitlines())


GENERATED = {"WALL.md", "archive/PROVED-archive.md"}
STALE = 45 * 60


def refresh_base_donor(head):
    """When pushing from a linked worktree, fast-forward the clean base checkout on `main` and
    refresh its `.lake/build` donor cache so newly created worktrees start warm."""
    try:
        common = pathlib.Path(git("rev-parse", "--path-format=absolute", "--git-common-dir"))
        base = common.parent
        if base.resolve() == REPO.resolve() or not (base / ".git").is_dir():
            return
        br = subprocess.run(["git", "symbolic-ref", "-q", "--short", "HEAD"],
                            cwd=base, capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "status", "--porcelain"],
                               cwd=base, capture_output=True, text=True).stdout.strip()
        if br != "main" or dirty:
            return
        ff = subprocess.run(["git", "merge", "--ff-only", head],
                            cwd=base, capture_output=True, text=True)
        if ff.returncode != 0:
            return
        src_build = REPO / ".lake" / "build"
        dst_lake = base / ".lake"
        if sys.platform == "darwin" and src_build.is_dir() and dst_lake.is_dir():
            tmp = dst_lake / "build.refresh"
            dst = dst_lake / "build"
            shutil.rmtree(tmp, ignore_errors=True)
            if subprocess.run(["cp", "-Rpc", str(src_build), str(tmp)]).returncode == 0:
                shutil.rmtree(dst, ignore_errors=True)
                tmp.rename(dst)
                if STAMP.is_file():
                    shutil.copy2(STAMP, dst_lake / "obelisk-check-passed")
    except Exception:
        pass


def lock_dir():
    return pathlib.Path(git("rev-parse", "--path-format=absolute", "--git-common-dir")) / "obelisk-push.lock"


def take_lock():
    d, said = lock_dir(), False
    while True:
        try:
            d.mkdir()
            (d / "owner").write_text(f"{os.getpid()} {REPO}\n")
            return d
        except FileExistsError:
            try:
                age = time.time() - d.stat().st_mtime
                owner = (d / "owner").read_text().strip()
            except OSError:
                continue
            pid = owner.split(" ", 1)[0]
            alive = pid.isdigit() and _alive(int(pid))
            # A holder is stale when its process is gone, not when it is old: a live push can wait
            # a long time for the build lock, and taking its lock would let two pushes race.
            if not alive and age > 60:
                print(f"push: removing the lock of a process that has ended ({owner})")
                release(d)
                continue
            if not said:
                print(f"push: another landing holds the lock ({owner}); waiting")
                said = True
            time.sleep(10)


def _alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def release(d):
    for f in d.glob("*"):
        f.unlink()
    try:
        d.rmdir()
    except OSError:
        pass


def catch_up():
    """Rebase onto origin/main, regenerate the generated lists, rerun the full check. '' on success."""
    # directoryRenames: a file one side added in a folder the other side moved goes to the
    # folder's new place, without a conflict.
    r = subprocess.run(["git", "-c", "merge.directoryRenames=true", "rebase", "origin/main"],
                       cwd=REPO, capture_output=True, text=True)
    while r.returncode != 0:
        unmerged = set(git("diff", "--name-only", "--diff-filter=U").splitlines())
        if not unmerged or unmerged - GENERATED:
            subprocess.run(["git", "rebase", "--abort"], cwd=REPO, capture_output=True)
            return ("the rebase onto origin/main conflicts in " + ", ".join(sorted(unmerged - GENERATED) or ["?"]) +
                    ": rebase by hand, resolve, rerun the check, then push")
        for f in unmerged:
            git("checkout", "--ours", "--", f)
            git("add", "--", f)
        r = subprocess.run(["git", "-c", "core.editor=true", "rebase", "--continue"], cwd=REPO,
                           capture_output=True, text=True,
                           env=dict(os.environ, GIT_EDITOR="true", EDITOR="true"))
    # A file main gained at a place this branch moved (or the other way round) goes to its place.
    subprocess.run([sys.executable, "-m", "tools.obelisk", "port"], cwd=REPO, capture_output=True)
    subprocess.run([sys.executable, "scripts/wall.py"], cwd=REPO, capture_output=True)
    if git("status", "--porcelain"):
        git("commit", "-q", "-a", "--amend", "--no-edit")
    print("push: main had moved; rebased, running the full check on the result")
    c = subprocess.run(["bash", "scripts/check.sh"], cwd=REPO, capture_output=True, text=True,
                       env=dict(os.environ, OBELISK_PUSHING="1"))
    if c.returncode != 0 or "check: ALL PASSED" not in c.stdout:
        return "the full check fails after the rebase onto origin/main:\n" + "\n".join(c.stdout.splitlines()[-15:])
    return ""


def run(argv):
    # OBELISK_PUSH_LOCK_HELD=1: the caller already holds the lock, so it is not taken or released here.
    if "--dry-run" in argv or os.environ.get("OBELISK_PUSH_LOCK_HELD") == "1":
        return attempt(argv)
    d = take_lock()
    try:
        return attempt(argv)
    finally:
        release(d)


def attempt(argv):
    dry = "--dry-run" in argv
    allow, it = set(), iter(argv)
    for a in it:
        if a == "--allow-delete":
            allow.add(next(it, ""))
    bad = []

    if git("status", "--porcelain"):
        bad.append("the working tree is not clean: commit or remove the changes first")

    git("fetch", "--quiet", "origin", "main")
    head, main = git("rev-parse", "HEAD"), git("rev-parse", "origin/main")
    behind = subprocess.run(["git", "merge-base", "--is-ancestor", main, head], cwd=REPO).returncode != 0
    if behind and not bad and not dry:
        why = catch_up()
        if why:
            print("push: REFUSED\n  - " + why)
            return 2
        head = git("rev-parse", "HEAD")
    if subprocess.run(["git", "merge-base", "--is-ancestor", main, head], cwd=REPO).returncode != 0:
        bad.append(f"HEAD is not a descendant of origin/main ({main[:7]}): run `git rebase origin/main`, "
                   "rerun the check, then push")

    here = tracked("HEAD")
    dropped = sorted(p for p in tracked("origin/main") - here - allow
                     if config.moved_path(p) not in here)
    if dropped:
        shown = "\n      ".join(dropped[:20]) + ("" if len(dropped) <= 20 else f"\n      ... and {len(dropped) - 20} more")
        bad.append("these files are on origin/main and missing from HEAD (a commit built on an older "
                   "state drops other people's work; rebase, do not reset):\n      " + shown +
                   "\n    if a deletion is intended, name it: --allow-delete <path>")

    stamp = STAMP.read_text().strip() if STAMP.exists() else ""
    if stamp != head and not bad and not dry:
        # No full check has passed on exactly this commit: run it here, under the push lock, so a
        # landing needs one full check (this one) rather than one before the push and another after
        # the catch-up rebase.
        print(f"push: no full check has passed on {head[:7]}; running it now")
        c = subprocess.run(["bash", "scripts/check.sh"], cwd=REPO, capture_output=True, text=True,
                           env=dict(os.environ, OBELISK_PUSHING="1"))
        if c.returncode != 0 or "check: ALL PASSED" not in c.stdout:
            print("push: REFUSED\n  - the full check fails on this commit:\n" +
                  "\n".join(c.stdout.splitlines()[-15:]))
            return 2
        stamp = STAMP.read_text().strip() if STAMP.exists() else ""
    if stamp != head:
        bad.append("the full check has not passed on this commit "
                   f"(last pass: {stamp[:7] or 'none'}; HEAD: {head[:7]}): run `bash scripts/check.sh`")

    if bad:
        print("push: REFUSED")
        for b in bad:
            print("  - " + b)
        return 2
    if head == main:
        print("push: nothing to push; HEAD is origin/main")
        return 0
    n = git("rev-list", "--count", f"{main}..{head}")
    if dry:
        print(f"push: OK to push {n} commit(s) to main (dry run; nothing pushed)")
        return 0
    for retry in range(3):
        r = subprocess.run(["git", "push", "origin", "HEAD:main"], cwd=REPO)
        if r.returncode == 0:
            refresh_base_donor(head)
            print(f"push: pushed {n} commit(s); main is {head[:7]}")
            return 0
        if retry == 2:
            break
        git("fetch", "--quiet", "origin", "main")
        new_main = git("rev-parse", "origin/main")
        if new_main == main:
            break
        main = new_main
        print(f"push: origin/main moved to {main[:7]} while pushing (retry {retry + 1}/2); catching up")
        why = catch_up()
        if why:
            print("push: REFUSED\n  - " + why)
            return 2
        head = git("rev-parse", "HEAD")
        here = tracked("HEAD")
        dropped = sorted(p for p in tracked("origin/main") - here - allow
                         if config.moved_path(p) not in here)
        if dropped:
            print("push: REFUSED\n  - files on origin/main missing from HEAD after catch-up: " +
                  ", ".join(dropped[:10]))
            return 2
        stamp = STAMP.read_text().strip() if STAMP.exists() else ""
        if stamp != head:
            print(f"push: REFUSED\n  - full check stamp ({stamp[:7] or 'none'}) does not match HEAD ({head[:7]})")
            return 2
        n = git("rev-list", "--count", f"{main}..{head}")
        if head == main:
            print("push: nothing to push; HEAD is origin/main")
            return 0
    print("push: git refused the push (main moved again?). Fetch, rebase, rerun the check, retry.")
    return 2
