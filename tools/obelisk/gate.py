"""The gates.

  python3 -m tools.obelisk gate fast [<Module> ...]
      Layer check (including spine connectivity, Bridges choice headers and canonical structures),
      WALL.md freshness, the hash lock, the source audit, the package check, the path references,
      the titles of the closed routes, the frozen names of the core package, the vocabulary ratchet
      across prose and Lean headers, the modules that do not need the Mathlib layer (report only),
      and a build of the modules named, the modules changed since origin/main, and the guard files
      of both. The build is run from the root package, which also builds a module of the core
      package. Minutes when warm.

  python3 -m tools.obelisk gate full
      Runs tools/check.sh: everything for the two live packages (`lake build` in `core/` alone,
      then at the root), ending `check: ALL PASSED`. The archive is not built here.

  python3 -m tools.obelisk gate archive
      The archive (`archive/`, its own Lake package): the package check, the layer check, the
      freshness of its list of results, the source audit, then `lake build` there, which builds
      its library and its guard files. Ends `gate archive: PASSED`. Long from a cold start.
"""
import os, subprocess, sys

from . import closed, config, lowest, names, packages, paths, vocab


def env():
    e = dict(os.environ)
    e["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + e.get("PATH", "")
    return e


def sh(*cmd, cwd=None):
    where = config.REPO / cwd if cwd else config.REPO
    print((f"({cwd}) " if cwd else "") + "$ " + " ".join(cmd), flush=True)
    return subprocess.run(list(cmd), cwd=str(where), env=env()).returncode


def git(*args):
    r = subprocess.run(["git", *args], cwd=str(config.REPO), capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else None


def changed_modules():
    """Lean modules that differ from the point where this branch left origin/main, with files
    not yet committed or tracked. Deleted files are left out, and so is the archive, which is
    its own package (`gate archive` builds it)."""
    base = git("merge-base", "HEAD", "origin/main") or "HEAD"
    names = (git("diff", "--name-only", base) or "").splitlines()
    names += (git("ls-files", "--others", "--exclude-standard") or "").splitlines()
    libs = (config.BASE_LIB, config.LAYERED_LIB, config.GUARD_LIB, config.TEST_LIB,
            config.NAMES_ROOT)
    out = []
    for p in names:
        if not p.endswith(".lean") or not (config.REPO / p).is_file():
            continue
        mod = config.module_of(p)
        # A file at its own place in one of the live libraries (not one at a place that moved).
        if mod.split(".")[0] in libs and config.source_of(mod) == p:
            out.append(mod)
    return sorted(set(out))


def build_targets(named):
    mods = list(dict.fromkeys(list(named) + changed_modules()))
    guards = [config.guard_module_of(m) for m in mods if config.guard_file_of(m)]
    return list(dict.fromkeys(mods + guards))


def report(step):
    """A step that prints and cannot fail the gate, whatever it returns or raises."""
    def run():
        try:
            step()
        except Exception as e:  # a report that breaks is said, not counted
            print(f"  (report not produced: {e})")
        return 0
    return run


def fast(named):
    steps = [
        ("layers",   lambda: sh("python3", "scripts/layers.py")),
        ("wall",     lambda: sh("python3", "scripts/wall.py", "--check")),
        ("lock",     lambda: sh("bash", "scripts/check_primitives.sh")),
        ("audit",    lambda: sh("python3", "scripts/audit.py")),
        ("packages", packages.check),
        ("paths",    paths.check),
        ("closed",   closed.check),
        ("names",    names.check),
        ("vocab",    vocab.check),
        ("lowest",   report(lowest.run)),
    ]
    failed = []
    for name, step in steps:
        sys.stdout.flush()
        if step() != 0:
            failed.append(name)
    targets = build_targets(named)
    if targets:
        if sh("lake", "build", *targets) != 0:
            failed.append("build")
    else:
        print("build: no module named and none changed since origin/main; nothing to build")
    if failed:
        print(f"gate fast: FAILED ({', '.join(failed)})")
        return 2
    print("gate fast: PASSED")
    return 0


def full():
    return sh("bash", "tools/check.sh")


def archive():
    steps = [
        ("packages", packages.check),
        ("layers",   lambda: sh("python3", "scripts/layers.py")),
        ("wall",     lambda: sh("python3", "scripts/wall.py", "--check")),
        ("audit",    lambda: sh("python3", "scripts/audit.py")),
        ("build",    lambda: sh("lake", "build", cwd=config.ARCHIVE_DIR)),
    ]
    failed = []
    for name, step in steps:
        sys.stdout.flush()
        if step() != 0:
            failed.append(name)
    if failed:
        print(f"gate archive: FAILED ({', '.join(failed)})")
        return 2
    print("gate archive: PASSED")
    return 0


def run(args):
    if not args or args[0] not in ("fast", "full", "archive"):
        print(__doc__)
        return 2
    if args[0] == "archive":
        return archive()
    return fast(args[1:]) if args[0] == "fast" else full()
