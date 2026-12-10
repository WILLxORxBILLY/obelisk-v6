"""List the modules that sit in a layer allowed to import Mathlib and do not need it.

  python3 -m tools.obelisk lowest

A layer with `core_only = False` in `config.LAYERS` may import the libraries in
`config.HEAVY_LIBS`. For each live module of such a layer (the folders in `config.ARCHIVE` are
left out), follow its imports through the modules of this repository. If none of them reaches a
library in `config.HEAVY_LIBS`, the module could live in a core-only layer; the line names the
one: the latest core-only layer among the modules it reaches, or the base library if it reaches
no layer. Reports only: the exit code is always 0.

Every name comes from `tools/obelisk/config.py`, so a later split of the repository into
packages changes that file and not this one.
"""
import re

from . import config, source

IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»]+)", re.M)


def imports_of(module):
    """The modules a repository module imports; None if it has no source file here."""
    f = config.REPO / config.source_of(module)
    if config.library_of(module) is None or not f.is_file():
        return None
    return IMPORT.findall(source.strip(f.read_text()))


def reach(module, cache):
    """Every module reached from `module` through the repository's own modules, itself left out."""
    if module in cache:
        return cache[module]
    cache[module] = set()  # an import cycle cannot build; this only stops a loop
    out = set()
    for imp in imports_of(module) or []:
        out.add(imp)
        out |= reach(imp, cache)
    cache[module] = out
    return out


def is_archive(module):
    parts = module.split(".")
    return len(parts) > 2 and parts[2] in config.ARCHIVE.get(parts[1], ())


def live_modules(layer):
    root = config.REPO / config.LAYERED_LIB / layer
    mods = [config.module_of(f.relative_to(config.REPO)) for f in sorted(root.rglob("*.lean"))]
    return [m for m in mods if not is_archive(m)]


def could_move_to(reached):
    """The latest core-only layer among the modules reached, or the base library."""
    order = config.layer_names()
    core = {layer.name for layer in config.LAYERS if layer.core_only}
    found = {config.area_of(m) for m in reached if config.library_of(m) == config.LAYERED_LIB}
    found = [a for a in found if a in core]
    uses_base = any(config.library_of(m) == config.BASE_LIB for m in reached)
    if not found:
        return config.BASE_LIB
    latest = max(found, key=order.index)
    if uses_base and latest not in config.MAY_IMPORT_BASE:
        later = [n for n in order[order.index(latest):] if n in core and n in config.MAY_IMPORT_BASE]
        return later[0] if later else latest
    return latest


def find():
    """(module, the layer it could move to) for each live module that reaches no heavy library."""
    cache, out, read = {}, [], 0
    for layer in config.LAYERS:
        if layer.core_only:
            continue
        for mod in live_modules(layer.name):
            read += 1
            reached = reach(mod, cache)
            if not any(m.split(".")[0] in config.HEAVY_LIBS for m in reached):
                out.append((mod, could_move_to(reached)))
    return out, read


def run(args=()):
    heavy = " or ".join(config.HEAVY_LIBS)
    found, read = find()
    for mod, target in found:
        print(f"  {mod}: reaches no {heavy}; could move to {target}")
    print(f"lowest: {len(found)} of {read} live modules in a layer that may import {heavy} "
          f"do not need it (a report; not a failure)")
    return 0
