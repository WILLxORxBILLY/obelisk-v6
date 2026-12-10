"""python3 -m tools.obelisk push [--allow-delete <path> ...] [--dry-run]

Push the current branch's commits to `main`, only if doing so cannot drop someone else's work.

It refuses unless all of these hold:
  1. the working tree is clean;
  2. after a fresh fetch, HEAD is a descendant of `origin/main` (a real rebase, so every commit on
     `main` is in HEAD's history);
  3. every file tracked on `origin/main` is still tracked in HEAD, apart from paths named with
     `--allow-delete` (a deletion has to be said out loud);
  4. the last full check passed on exactly this commit (`tools/check.sh` writes the stamp).

Then it pushes HEAD to `main` as a fast-forward. It never forces.

Why: on 9 December 2026 a commit built with `git reset --soft origin/main` was pushed after `main`
had moved. Its tree came from the older state, so it silently removed three files another session had
just landed. Check 2 alone would not have caught that (the commit was a descendant); check 3 does.
"""
import pathlib, subprocess, sys

REPO = pathlib.Path(__file__).resolve().parents[2]
STAMP = REPO / ".lake" / "obelisk-check-passed"


def git(*args, check=True):
    r = subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise SystemExit(f"push: git {' '.join(args)} failed: {r.stderr.strip()}")
    return r.stdout.strip()


def tracked(rev):
    return set(git("ls-tree", "-r", "--name-only", rev).splitlines())


def run(argv):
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
    if subprocess.run(["git", "merge-base", "--is-ancestor", main, head], cwd=REPO).returncode != 0:
        bad.append(f"HEAD is not a descendant of origin/main ({main[:7]}): run `git rebase origin/main`, "
                   "rerun the check, then push")

    dropped = sorted(tracked("origin/main") - tracked("HEAD") - allow)
    if dropped:
        shown = "\n      ".join(dropped[:20]) + ("" if len(dropped) <= 20 else f"\n      ... and {len(dropped) - 20} more")
        bad.append("these files are on origin/main and missing from HEAD (a commit built on an older "
                   "state drops other people's work; rebase, do not reset):\n      " + shown +
                   "\n    if a deletion is intended, name it: --allow-delete <path>")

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
    r = subprocess.run(["git", "push", "origin", "HEAD:main"], cwd=REPO)
    if r.returncode != 0:
        print("push: git refused the push (main moved again?). Fetch, rebase, rerun the check, retry.")
        return 2
    print(f"push: pushed {n} commit(s); main is {head[:7]}")
    return 0
