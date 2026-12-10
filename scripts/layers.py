#!/usr/bin/env python3
"""Import-order check for the v6 root (no build needed).

Two libraries. `Obelisk` holds the locked primitives, v5's geometry and the theorems about
them; every module in it imports only `Obelisk.*` and Lean core. The root `ObeliskV6` is a
stack of layers. A module in one layer may import
only its own layer and the layers before it. A layer marked core-only may
import nothing outside the root except Lean core (`Init`, `Std`, `Lean`), so
"Lean core only" is a checked property of the layer, not a sentence in a file
header. Every module has exactly one guard file, at the mirror of its path under `Guardrails/`
(`Guardrails/ObeliskV6/Fusion/Ising.lean` for `ObeliskV6.Fusion.Ising`). That guard file imports
its module, every public theorem and definition of the module has its own entry in it, there is
no guard file without a module, and `Guardrails.lean` imports exactly the guard files.

The archive (`archive/`, its own Lake package) is outside the layers. It is checked here to
import only Mathlib and its own modules, to be reached whole from its root file, and to have a
guard entry for every public declaration in `archive/ArchiveGuardrails/`. (Lean core counts as
part of the toolchain, as it does for the layers.) No live module may
import it. Exit 0 = clean, 2 = violation.

To change the order, or to let a layer use Mathlib or Physlib, edit LAYERS
in `tools/obelisk/config.py`. That edit is the decision; the diff shows it.
"""
import pathlib, re, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from audit import strip  # drops comments and string contents
from guardgen import decls, missing  # the declarations of a file; the guard entries one lacks
from tools.obelisk import config  # the layer table and the library names, as data

ROOT = config.LAYERED_LIB
# (layer, core_only), in import order: earlier layers know nothing of later ones.
LAYERS = [(layer.name, layer.core_only) for layer in config.LAYERS]
# The library of the locked file. Core-only; imports nothing from the root.
PRIM = config.BASE_LIB
# Under PRIM, modules in this folder add something the locked file does not give (a distance, a
# Hamiltonian) and say so. Nothing else in PRIM may import them.
READINGS = config.READINGS
# Layers of the root that may import PRIM. Each such module says what it chooses in order to
# join the two libraries.
MAY_IMPORT_PRIM = config.MAY_IMPORT_BASE
# Not layers: nothing in a layer may import these.
OUTSIDE = config.OUTSIDE
CORE = config.LEAN_CORE
GUARD = config.GUARD_LIB   # Guardrails.lean and one guard file for each module; imported by nothing
TEST = config.TEST_LIB     # the dependency smoke test, under config.TEST_DIR; not a layer
ARCHIVE, AGUARD = config.ARCHIVE_LIB, config.ARCHIVE_GUARD_LIB  # the archive package's libraries

IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»]+)", re.M)
ORDER = {name: i for i, (name, _) in enumerate(LAYERS)}
CORE_ONLY = {name for name, core in LAYERS if core}


def top(mod: str) -> str:
    return mod.split(".")[0]


def area(mod: str):
    """The layer (or OUTSIDE name) a root module belongs to; None for the root itself."""
    parts = mod.split(".")
    return parts[1] if len(parts) > 1 else None


def archive(repo: pathlib.Path, bad: list):
    """Check the archive package; append violations to `bad`. Returns (modules, declarations)."""
    adir = repo / config.ARCHIVE_DIR
    parts = [name for name, _ in config.ARCHIVE_PARTS]
    if not (adir / f"{ARCHIVE}.lean").is_file():
        bad.append(f"{config.ARCHIVE_DIR}/{ARCHIVE}.lean: the root file of the archive is missing")
    amods = {}
    for f in [adir / f"{ARCHIVE}.lean"] + sorted((adir / ARCHIVE).rglob("*.lean")):
        if f.exists():
            amods[".".join(f.relative_to(adir).with_suffix("").parts)] = \
                IMPORT.findall(strip(f.read_text()))
    if len(amods) < 2:
        bad.append(f"{config.ARCHIVE_DIR}/{ARCHIVE}/: the folder is missing or holds no .lean file")
    for mod, imports in amods.items():
        if mod != ARCHIVE and area(mod) not in parts:
            bad.append(f"{mod}: '{area(mod)}' is not a declared part of the archive "
                       f"(see ARCHIVE_PARTS in tools/obelisk/config.py)")
        for imp in imports:
            if top(imp) in CORE:
                continue  # Lean core is part of the toolchain
            if top(imp) != ARCHIVE and top(imp) not in config.ARCHIVE_MAY_IMPORT:
                bad.append(f"{mod}: the archive imports only "
                           f"{', '.join(config.ARCHIVE_MAY_IMPORT)} and its own modules, not {imp}")
            elif mod == ARCHIVE and top(imp) != ARCHIVE:
                bad.append(f"{mod}: the root file imports only {ARCHIVE}.* modules, not {imp}")
    seen, todo = set(), [ARCHIVE]
    while todo:
        m = todo.pop()
        if m in seen or m not in amods:
            continue
        seen.add(m)
        todo.extend(amods[m])
    for mod in sorted(set(amods) - seen):
        bad.append(f"{mod}: not imported from {ARCHIVE}.lean, so it is never built or kernel-checked")
    # One guard file for each part, importing only that part; nothing unguarded.
    guarded, gtext = {}, {}
    for f in sorted((adir / AGUARD).glob("*.lean")) if (adir / AGUARD).is_dir() else []:
        a = f.stem
        if a not in parts:
            bad.append(f"{AGUARD}.{a}: '{a}' is not a declared part of the archive")
            continue
        gtext[a] = f.read_text()
        for imp in IMPORT.findall(strip(gtext[a])):
            if top(imp) != ARCHIVE or area(imp) != a:
                bad.append(f"{AGUARD}.{a}: imports {imp}; it may import only {ARCHIVE}.{a} modules")
            guarded[imp] = a
    for mod in sorted(m for m in amods if m != ARCHIVE and m not in guarded):
        bad.append(f"{mod}: not imported by {config.ARCHIVE_DIR}/{AGUARD}/{area(mod)}.lean, "
                   f"so nothing locks its results")
    n_decl = 0
    for mod in sorted(m for m in amods if m in guarded):
        src = f"{config.ARCHIVE_DIR}/" + mod.replace(".", "/") + ".lean"
        found, unread = decls(repo / src)
        for ln, line in unread:
            bad.append(f"{src}:{ln}: a declaration in a form the guard check does not read: {line}")
        for kind, full in found:
            n_decl += 1
            for cmd in missing(kind, full, gtext[guarded[mod]]):
                bad.append(f"{full} ({kind}, {src}): no `{cmd}` entry in "
                           f"{config.ARCHIVE_DIR}/{AGUARD}/{guarded[mod]}.lean; from "
                           f"{config.ARCHIVE_DIR}/ run python3 ../scripts/guardgen.py "
                           f"{AGUARD}/{guarded[mod]}.lean {mod}")
    agg = adir / f"{AGUARD}.lean"
    want = sorted(f"{AGUARD}.{f.stem}" for f in (adir / AGUARD).glob("*.lean"))
    got = sorted(IMPORT.findall(strip(agg.read_text()))) if agg.is_file() else None
    if got != want:
        bad.append(f"{config.ARCHIVE_DIR}/{AGUARD}.lean: must import exactly {want}, found {got}")
    return len(amods), n_decl


def main(repo: pathlib.Path) -> int:
    bad, mods = [], {}
    # A library whose root file or folder is missing or empty would pass every check below with
    # nothing read, so that is a violation of its own.
    for lib in (ROOT, PRIM, GUARD):
        if not (repo / f"{lib}.lean").is_file():
            bad.append(f"{lib}.lean: the root file of the library is missing")
        if not any((repo / lib).rglob("*.lean")):
            bad.append(f"{lib}/: the folder is missing or holds no .lean file")
    files = [repo / f"{ROOT}.lean"] + sorted((repo / ROOT).rglob("*.lean"))
    for f in files:
        mod = ".".join(f.relative_to(repo).with_suffix("").parts)
        mods[mod] = IMPORT.findall(strip(f.read_text()))

    for mod, imports in mods.items():
        a = area(mod)
        if a is None:  # the root file
            for imp in imports:
                if top(imp) != ROOT:
                    bad.append(f"{mod}: the root imports only {ROOT}.* modules, not {imp}")
            continue
        if a not in ORDER and a not in OUTSIDE:
            bad.append(f"{mod}: '{a}' is not a declared layer (see LAYERS in tools/obelisk/config.py)")
            continue
        for imp in imports:
            if top(imp) in (ARCHIVE, AGUARD):
                bad.append(f"{mod}: imports {imp}; no live module imports the archive")
            elif top(imp) == TEST:
                bad.append(f"{mod}: imports {imp}; no layer imports the smoke test")
            elif top(imp) == GUARD:
                bad.append(f"{mod}: nothing in the root imports {GUARD}")
            elif top(imp) == ROOT:
                b = area(imp)
                if a in OUTSIDE:
                    continue
                if b is None:
                    bad.append(f"{mod}: a layer does not import the root file {ROOT}")
                elif b in OUTSIDE:
                    bad.append(f"{mod}: layer {a} imports {imp}, which is outside the layers")
                elif b not in ORDER:
                    bad.append(f"{mod}: imports {imp}, and '{b}' is not a declared layer")
                elif ORDER[b] > ORDER[a]:
                    bad.append(f"{mod}: layer {a} imports {imp} from the later layer {b}")
            elif top(imp) == PRIM:
                if a not in MAY_IMPORT_PRIM:
                    bad.append(f"{mod}: layer {a} may not import {imp} (only {sorted(MAY_IMPORT_PRIM)} may)")
            elif a in CORE_ONLY and top(imp) not in CORE:
                bad.append(f"{mod}: layer {a} is core-only and imports {imp}")

    # The library of the primitives: core-only, self-contained, all reached from its root file.
    pmods = {}
    for f in [repo / f"{PRIM}.lean"] + sorted((repo / PRIM).rglob("*.lean")):
        if f.exists():
            pmods[".".join(f.relative_to(repo).with_suffix("").parts)] = IMPORT.findall(strip(f.read_text()))
    for mod, imports in pmods.items():
        for imp in imports:
            if top(imp) != PRIM and top(imp) not in CORE:
                bad.append(f"{mod}: {PRIM} is core-only and self-contained; it imports {imp}")
            if imp.startswith(f"{PRIM}.{READINGS}.") and not mod.startswith(f"{PRIM}.{READINGS}.") and mod != PRIM:
                bad.append(f"{mod}: imports the reading {imp}; only {PRIM}.lean and other readings may")
    pseen, ptodo = set(), [PRIM]
    while ptodo:
        m = ptodo.pop()
        if m in pseen or m not in pmods:
            continue
        pseen.add(m)
        ptodo.extend(pmods[m])
    for mod in sorted(set(pmods) - pseen):
        bad.append(f"{mod}: not imported from {PRIM}.lean, so it is never built or kernel-checked")

    # Every module must be reached from the root, or `lake build` and `lake check` skip it.
    seen, todo = set(), [ROOT]
    while todo:
        m = todo.pop()
        if m in seen or m not in mods:
            continue
        seen.add(m)
        todo.extend(mods[m])
    for mod in sorted(set(mods) - seen):
        bad.append(f"{mod}: not imported from {ROOT}.lean, so it is never built or kernel-checked")

    # Guardrails: one guard file for each module, at the mirror of the module's path.
    tdir = repo / config.TEST_DIR
    tmods = {".".join(g.relative_to(tdir).with_suffix("").parts)
             for g in sorted((tdir / TEST).rglob("*.lean"))}
    if not tmods:
        bad.append(f"{config.TEST_DIR}/{TEST}/: the folder is missing or holds no .lean file")
    # The modules that need a guard file: all but the two root files. The smoke test's modules
    # too, so that the default build reaches them; they are not results.
    live = {m for m in mods if area(m) is not None} | {m for m in pmods if m != PRIM} | tmods
    fix = "python3 -m tools.obelisk guardgen"
    gfiles = config.guard_files(repo)
    gtext = {}
    for g in gfiles:
        mod = config.guarded_module_of(g)
        if mod not in live:
            if "/" not in g[len(GUARD) + 1:]:
                bad.append(f"{g}: a guard file for a whole layer; each module has its own guard "
                           f"file now. Run python3 scripts/split_guards.py to split it")
            else:
                bad.append(f"{g}: a guard file with no module: {mod} does not exist "
                           f"(the guard file of a module is at the mirror of its path)")
            continue
        gtext[mod] = (repo / g).read_text()
        imports = IMPORT.findall(strip(gtext[mod]))
        if mod not in imports:
            bad.append(f"{g}: does not import its module {mod}, so it locks nothing of it")
        for imp in imports:
            if imp != mod:
                bad.append(f"{g}: imports {imp}; the guard file of {mod} imports only {mod}")
    for mod in sorted(live - set(gtext)):
        g = config.guard_file_of(mod)
        if g is None:
            continue  # not in a declared layer: reported above
        if not (repo / g).is_file():
            bad.append(f"{mod}: no guard file at {g}, so nothing locks its results; run {fix} {mod}")
    # Every public declaration of a module has its own entry in the module's guard file: a
    # theorem its `#print axioms` and `#check`, a definition its `#print` (or `#print equations`).
    # Read from the source with guardgen's parser, so a declaration it cannot read is a violation
    # too. Not covered: `instance`, and anything a macro or `deriving` generates.
    n_decl = 0
    for mod in sorted(m for m in gtext if m not in tmods):  # the smoke test is not a result
        if area(mod) in OUTSIDE and top(mod) == ROOT:
            continue
        src = mod.replace(".", "/") + ".lean"
        found, unread = decls(repo / src)
        for ln, line in unread:
            bad.append(f"{src}:{ln}: a declaration in a form the guard check does not read: {line}")
        for kind, full in found:
            n_decl += 1
            for cmd in missing(kind, full, gtext[mod]):
                bad.append(f"{full} ({kind}, {src}): no `{cmd}` entry in "
                           f"{config.guard_file_of(mod)}; run {fix} {mod}")
    agg = repo / config.GUARD_AGGREGATOR
    if agg.exists():
        want = {config.module_of(g) for g in gfiles}
        got = IMPORT.findall(strip(agg.read_text()))
        for m in sorted(want - set(got)):
            bad.append(f"{config.GUARD_AGGREGATOR}: does not import {m}, so the guard file "
                       f"{m.replace('.', '/')}.lean is never built; run {fix} with its module, "
                       f"or python3 scripts/split_guards.py")
        for m in sorted(set(got) - want):
            bad.append(f"{config.GUARD_AGGREGATOR}: imports {m}, which is not a guard file")
        for m in sorted({m for m in got if got.count(m) > 1}):
            bad.append(f"{config.GUARD_AGGREGATOR}: imports {m} more than once")

    n_arch, n_adecl = archive(repo, bad)

    print(f"layers: {PRIM}: {len(pmods)} modules (core-only)")
    print(f"layers: {ROOT}: {len(mods)} modules; order " + " -> ".join(n for n, _ in LAYERS))
    print(f"layers: {GUARD}: {len(gfiles)} guard files, one for each module; {n_decl} public "
          f"declarations read from the source")
    print(f"layers: {config.ARCHIVE_DIR}/ ({ARCHIVE}): {n_arch} modules, {n_adecl} public "
          f"declarations; imports only {', '.join(config.ARCHIVE_MAY_IMPORT)} and its own modules")
    for b in bad:
        print("  VIOLATION", b)
    print("layers: CLEAN" if not bad else f"layers: {len(bad)} violation(s)")
    return 0 if not bad else 2


if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent.parent
    sys.exit(main(pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here))
