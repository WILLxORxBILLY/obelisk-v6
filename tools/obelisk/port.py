"""Carry a branch across the move into the core package.

  python3 -m tools.obelisk port [--dry-run]

The core package (`core/`, no Mathlib) holds `Obelisk.lean`, `Obelisk/`, the core-only layers of
`ObeliskV6/` and the guard files of those. A branch cut before that move may hold files at the
places they had then: a new module at `ObeliskV6/Forms/New.lean`, its guard file at
`Guardrails/ObeliskV6/Forms/New.lean`. Module names did not change, so no import line and no
guard entry needs an edit: only the files move. This command, run from a branch already rebased
on `origin/main`:

  1. moves every file at an old place to its new one (`config.moved_path` is the rule), with
     `git mv` for a tracked file, so its history follows;
  2. adds to each root file the import line of every module it must import and does not
     (`core/Obelisk.lean` imports every module of the core package, `ObeliskV6.lean` every module
     of the layered library);
  3. writes the import block of `Guardrails.lean` again from the guard files on disk.

It changes the bytes of no module and no guard file. Run twice, the second run changes nothing.
If a file exists at both the old place and the new one with different bytes it stops before
changing anything and names the pair. Exit 0 = the tree is in the layout; 2 = stopped.
"""
import re, subprocess

from . import config, guardgen

IMPORT = re.compile(r"^import (\S+)[^\n]*$", re.M)


def git(repo, *args):
    return subprocess.run(["git", *args], cwd=str(repo), capture_output=True, text=True)


def files_at_old_places(repo):
    """[(old path, new path, tracked)] for every file, tracked or not, at a place that moved."""
    tracked = set(git(repo, "ls-files").stdout.splitlines())
    other = set(git(repo, "ls-files", "--others", "--exclude-standard").stdout.splitlines())
    out = []
    for p in sorted(tracked | other):
        new = config.moved_path(p)
        if new and (repo / p).is_file():
            out.append((p, new, p in tracked))
    return out


def move_files(repo, dry=False):
    """Move the files at old places. Returns (moved, dropped, clashes): `dropped` are old files
    whose new place already held the same bytes; `clashes` are pairs with different bytes, and
    when there is one nothing is moved."""
    found = files_at_old_places(repo)
    clashes = [(old, new) for old, new, _ in found
               if (repo / new).is_file() and (repo / new).read_bytes() != (repo / old).read_bytes()]
    if clashes:
        return [], [], clashes
    moved, dropped = [], []
    for old, new, tracked in found:
        if (repo / new).is_file():
            dropped.append(old)
            if not dry:
                if tracked:
                    git(repo, "rm", "-q", "-f", "--", old)
                else:
                    (repo / old).unlink()
            continue
        moved.append((old, new))
        if dry:
            continue
        (repo / new).parent.mkdir(parents=True, exist_ok=True)
        if tracked:
            r = git(repo, "mv", "--", old, new)
            if r.returncode != 0:
                raise SystemExit(f"port: git mv {old} {new} failed: {r.stderr.strip()}")
        else:
            (repo / old).rename(repo / new)
    if not dry:
        # Folders left empty by the move.
        for old, _, _ in found:
            d = (repo / old).parent
            while d != repo and d.is_dir() and not any(d.iterdir()):
                d.rmdir()
                d = d.parent
    return moved, dropped, []


def add_import(root_file, module, dry=False):
    """Add `import <module>` to a root file: after the last import of the same library if there
    is one, else after the last import. True if the line was missing."""
    text = root_file.read_text() if root_file.is_file() else ""
    found = list(IMPORT.finditer(text))
    if any(m.group(1) == module for m in found):
        return False
    lib = module.split(".")[0]
    same = [m for m in found if m.group(1).split(".")[0] == lib]
    last = (same or found or [None])[-1]
    if not dry:
        if last is None:
            root_file.write_text(f"import {module}\n" + text)
        else:
            root_file.write_text(text[:last.end()] + f"\nimport {module}" + text[last.end():])
    return True


def live_modules(repo):
    """Every module of the two libraries that has a file at its place, root files left out: the
    base library by name, then the layers in their order, each by name."""
    base = (repo / config.source_of(config.BASE_LIB)).parent / config.BASE_LIB
    out = sorted(config.module_of(f.relative_to(repo).as_posix()) for f in base.rglob("*.lean"))
    for layer in config.layer_names():
        single, folder = config.layer_paths(layer)
        if (repo / single).is_file():
            out.append(config.module_of(single))
        out += sorted(config.module_of(f.relative_to(repo).as_posix())
                      for f in (repo / folder).rglob("*.lean"))
    return out


def add_root_imports(repo, dry=False):
    """Add the import lines the root files lack. Returns [(root file, module)]."""
    mods = live_modules(repo)
    # In core/Obelisk.lean the layered modules follow the order ObeliskV6.lean imports them.
    layered_root = repo / config.source_of(config.LAYERED_LIB)
    order = {m.group(1): i for i, m in enumerate(IMPORT.finditer(
        layered_root.read_text() if layered_root.is_file() else ""))}
    mods.sort(key=lambda m: (m.split(".")[0] != config.BASE_LIB, order.get(m, len(order))))
    added = []
    for mod in mods:
        for root in config.root_files_of(mod):
            if add_import(repo / root, mod, dry):
                added.append((root, mod))
    return added


def run(args):
    dry = "--dry-run" in args
    if [a for a in args if a != "--dry-run"]:
        print(__doc__)
        return 2
    repo = config.REPO
    moved, dropped, clashes = move_files(repo, dry)
    if clashes:
        for old, new in clashes:
            print(f"  STOPPED {old} and {new} both exist, with different bytes: keep one, "
                  f"at {new}, and run port again")
        print(f"port: {len(clashes)} clash(es); nothing changed")
        return 2
    would = "would be " if dry else ""
    for old, new in moved:
        print(f"  {would}moved {old} -> {new}")
    for old in dropped:
        print(f"  {would}removed {old} (the same bytes are at {config.moved_path(old)})")
    added = add_root_imports(repo, dry)
    for root, mod in added:
        print(f"  {would}added `import {mod}` to {root}")
    agg = False if dry else guardgen.write_aggregator(repo)
    if agg:
        print(f"  {config.GUARD_AGGREGATOR}: import block written again from the guard files")
    if not (moved or dropped or added or agg):
        print("port: nothing at an old place and no import line missing; nothing changed")
    else:
        print(f"port: {len(moved)} file(s) {would}moved, {len(dropped)} duplicate(s) {would}removed, "
              f"{len(added)} import line(s) {would}added"
              + ("" if dry else ". Next: python3 scripts/layers.py"))
    return 0
