"""Land modules: one command from a written file to a checked tree.

  python3 -m tools.obelisk land <Module> [<Module> ...] [--rebase]

In order:
  0. with --rebase: fetch, and rebase the current branch on origin/main;
  1. add `import <Module>` to the library's root file if it is missing;
  2. check the layer order;
  3. `lake build` the modules;
  4. append the missing guard entries to each module's guard file;
  5. regenerate WALL.md;
  6. run the fast gate (which builds the guard files that changed).

It stops at the first step that fails and says which. It does not commit or push: when it ends
`land: DONE`, run `bash scripts/check.sh`, then commit.
"""
import re, subprocess

from . import config, gate, guardgen


def add_root_import(module):
    """Add the module's import to its root file, after the last import. True if it was added."""
    root = config.REPO / config.root_file_of(module)
    text = root.read_text()
    if re.search(rf"^import {re.escape(module)}\s*$", text, re.M):
        return False
    last = None
    for m in re.finditer(r"^import \S+[^\n]*$", text, re.M):
        last = m
    if last is None:
        root.write_text(f"import {module}\n" + text)
    else:
        root.write_text(text[:last.end()] + f"\nimport {module}" + text[last.end():])
    return True


def rebase():
    if gate.sh("git", "fetch", "origin") != 0:
        return "git fetch failed"
    if gate.sh("git", "rebase", "--autostash", "origin/main") != 0:
        return ("the rebase stopped. Resolve it (or `git rebase --abort`) and run land again. "
                "For WALL.md and the guard files, take origin/main's side: land writes them again")
    return None


def run(args):
    mods = [a for a in args if not a.startswith("--")]
    flags = {a for a in args if a.startswith("--")}
    if not mods or flags - {"--rebase"}:
        print(__doc__)
        return 2
    mods = [m[:-len(".lean")].replace("/", ".") if m.endswith(".lean") else m for m in mods]

    def stop(step, why):
        print(f"land: STOPPED at {step}: {why}")
        return 2

    problems = []
    for m in mods:
        if config.guard_file_of(m) is None:
            problems.append(f"{m} is not a module of a declared layer")
        elif not (config.REPO / config.source_of(m)).is_file():
            problems.append(f"{config.source_of(m)} does not exist")
        elif not (config.REPO / config.guard_file_of(m)).is_file():
            problems.append(f"{config.guard_file_of(m)} does not exist; a new guard file is made "
                            f"by hand, with its header, and added to {config.GUARD_LIB}.lean")
    if problems:
        return stop("the module names", "; ".join(problems))

    if "--rebase" in flags:
        why = rebase()
        if why:
            return stop("rebase", why)
    for m in mods:
        if add_root_import(m):
            print(f"land: added `import {m}` to {config.root_file_of(m)}")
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
    if gate.sh("lake", "build", *mods) != 0:
        return stop("lake build", "the modules do not build")
    groups, failures = guardgen.group_by_guard_file(mods)
    for g, ms in groups.items():
        failures += guardgen.generate(config.REPO / g, ms)
    if guardgen.report(failures):
        return stop("the guard entries", f"{len(failures)} failure(s), listed above")
    if gate.sh("python3", "scripts/wall.py") != 0:
        return stop("WALL.md", "scripts/wall.py reported a violation")
    if gate.fast(mods) != 0:
        return stop("the fast gate", "see above")
    print("land: DONE. Next: bash scripts/check.sh, then commit.")
    return 0
