"""Land modules: one command from a written file to a checked tree.

  python3 -m tools.obelisk land <Module> [<Module> ...] [--rebase]

In order:
  0. with --rebase: fetch, and rebase the current branch on origin/main;
  1. add `import <Module>` to each root file that must import it, if it is missing
     (`ObeliskV6.lean` for a module of the layers; `core/Obelisk.lean` for a module of the core
     package, so that `import Obelisk` gives the whole core package);
  2. check the layer order;
  3. `lake build` the modules;
  4. write the missing guard entries into each module's own guard file (made if it is not
     there) and its import line into Guardrails.lean;
  5. regenerate WALL.md;
  6. run the fast gate (which builds the guard files that changed).

Steps 3-6 wait for the machine-wide build lock that `bash scripts/check.sh` also takes, so only
one Lean build or full check runs at a time.

A landing adds one guard file for each new module and edits no guard file of another module.

It stops at the first step that fails and says which. It does not commit or push: when it ends
`land: DONE`, commit, then `python3 -m tools.obelisk push` (it runs the full check itself if none
has passed on the commit).
"""
import os
import subprocess

from . import config, gate, guardgen, machinelock, port


def add_root_imports(module):
    """Add the module's import to each root file that must import it. Returns the root files
    it was added to."""
    return [root for root in config.root_files_of(module)
            if port.add_import(config.REPO / root, module)]


def rebase():
    if gate.sh("git", "fetch", "origin") != 0:
        return "git fetch failed"
    # directoryRenames: a file this branch added in a folder that origin/main has moved goes to
    # the folder's new place.
    if gate.sh("git", "-c", "merge.directoryRenames=true", "rebase", "--autostash",
               "origin/main") != 0:
        return ("the rebase stopped. Resolve it (or `git rebase --abort`) and run land again. "
                "For WALL.md and the guard files, take origin/main's side: land writes them again")
    return None


def run(args):
    mods = [a for a in args if not a.startswith("--")]
    flags = {a for a in args if a.startswith("--")}
    if not mods or flags - {"--rebase"}:
        print(__doc__)
        return 2
    mods = [config.module_of(m) if m.endswith(".lean") else m for m in mods]

    def stop(step, why):
        print(f"land: STOPPED at {step}: {why}")
        return 2

    def problems():
        out = []
        for m in mods:
            if config.guard_file_of(m) is None:
                out.append(f"{m} is not a module of a declared layer")
            elif not (config.REPO / config.source_of(m)).is_file():
                old = [p for p, new, _ in port.files_at_old_places(config.REPO)
                       if new == config.source_of(m)]
                out.append(f"{config.source_of(m)} does not exist"
                           + (f" ({old[0]} is where it was before the core package; run "
                              f"python3 -m tools.obelisk port)" if old else ""))
        return out

    if (os.environ.get("OBELISK_ALLOW_COLD_BUILD") != "1"
            and not (config.REPO / ".lake" / "build" / "lib" / "lean" / "Obelisk").is_dir()):
        return stop("the .lake cache",
                    ".lake/build/lib/lean/Obelisk is missing (a cold build replays all of Mathlib); "
                    "clone a warm cache first (`cp -Rpc ~/Developer/obelisk-v6/.lake .lake`) "
                    "or set OBELISK_ALLOW_COLD_BUILD=1")
    if "--rebase" in flags:
        why = rebase()
        if why:
            return stop("rebase", why)
    if problems():
        return stop("the module names", "; ".join(problems()))
    for m in mods:
        for root in add_root_imports(m):
            print(f"land: added `import {m}` to {root}")
    r = subprocess.run(["python3", "scripts/layers.py"], cwd=str(config.REPO),
                       capture_output=True, text=True)
    print(r.stdout, end="")
    if r.returncode != 0:
        # Missing guard entries are expected before step 4; any other violation stops here.
        other = [l for l in r.stdout.splitlines() if "VIOLATION" in l and "entry in" not in l
                 and "nothing locks its results" not in l]
        if other or "VIOLATION" not in r.stdout:
            return stop("the layer check", (r.stderr.strip() or
                        f"{len(other)} violation(s) that guard entries will not fix"))
        print("land: the violations above are missing guard entries; the next steps write them")
    # Steps 3-6 build Lean; they take the machine-wide lock that tools/check.sh takes, so that
    # landings and full checks run one at a time and do not exhaust memory together.
    with machinelock.held("land"):
        if gate.sh("lake", "build", *mods) != 0:
            return stop("lake build", "the modules do not build")
        failures = guardgen.generate_modules(mods)
        if guardgen.report(failures):
            return stop("the guard entries", f"{len(failures)} failure(s), listed above")
        if gate.sh("python3", "scripts/wall.py") != 0:
            return stop("WALL.md", "scripts/wall.py reported a violation")
        if gate.fast(mods) != 0:
            return stop("the fast gate", "see above")
    print("land: DONE. Next: commit, then python3 -m tools.obelisk push (it runs the full check).")
    return 0
