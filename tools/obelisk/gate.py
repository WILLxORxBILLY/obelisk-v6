"""The two gates.

  python3 -m tools.obelisk gate fast [<Module> ...]
      Layer check, WALL.md freshness, the hash lock, the source audit, the package check, the
      path references, the vocabulary count (warning only), and a build of the modules named,
      the modules changed since origin/main, and the guard files of both. Minutes when warm.

  python3 -m tools.obelisk gate full
      Runs tools/check.sh: everything, ending `check: ALL PASSED`.
"""
import os, subprocess, sys

from . import config, packages, paths, vocab


def env():
    e = dict(os.environ)
    e["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + e.get("PATH", "")
    return e


def sh(*cmd):
    print("$ " + " ".join(cmd), flush=True)
    return subprocess.run(list(cmd), cwd=str(config.REPO), env=env()).returncode


def git(*args):
    r = subprocess.run(["git", *args], cwd=str(config.REPO), capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else None


def changed_modules():
    """Lean modules that differ from the point where this branch left origin/main, with files
    not yet committed or tracked. Deleted files are left out."""
    base = git("merge-base", "HEAD", "origin/main") or "HEAD"
    names = (git("diff", "--name-only", base) or "").splitlines()
    names += (git("ls-files", "--others", "--exclude-standard") or "").splitlines()
    libs = (config.BASE_LIB, config.LAYERED_LIB, config.GUARD_LIB)
    out = []
    for p in names:
        if p.endswith(".lean") and p.split("/")[0].replace(".lean", "") in libs \
                and (config.REPO / p).is_file():
            out.append(config.module_of(p))
    return sorted(set(out))


def build_targets(named):
    mods = list(dict.fromkeys(list(named) + changed_modules()))
    guards = [config.guard_module_of(m) for m in mods]
    return list(dict.fromkeys(mods + [g for g in guards if g]))


def fast(named):
    steps = [
        ("layers",   lambda: sh("python3", "scripts/layers.py")),
        ("wall",     lambda: sh("python3", "scripts/wall.py", "--check")),
        ("lock",     lambda: sh("bash", "scripts/check_primitives.sh")),
        ("audit",    lambda: sh("python3", "scripts/audit.py")),
        ("packages", packages.check),
        ("paths",    paths.check),
        ("vocab",    vocab.run),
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


def run(args):
    if not args or args[0] not in ("fast", "full"):
        print(__doc__)
        return 2
    return fast(args[1:]) if args[0] == "fast" else full()
