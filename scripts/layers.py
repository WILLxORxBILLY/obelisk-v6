#!/usr/bin/env python3
"""Import-order check for the two live packages (no build needed).

Two libraries in two Lake packages. The core package (`core/`, no `require`, Lean core only)
holds `Obelisk`: the locked primitives, v5's geometry and the theorems about them; every module
in it imports only `Obelisk.*` and Lean core. `ObeliskV6` is a stack of layers. Its core-only
layers are in the core package too, the others in the root package, which requires the core
package by path. A module in one layer may import only its own layer and the layers before it.
A layer marked core-only may import nothing outside the two libraries except Lean core (`Init`,
`Std`, `Lean`), so "Lean core only" is a checked property of the layer, not a sentence in a file
header.

The core package stands alone: nothing under `core/` imports Mathlib, Physlib or any module
outside `core/`; `core/lakefile.toml` has no `[[require]]` and `core/lake-manifest.json` lists no
package; every module is claimed by a library of its own package and by none of the other; and
`core/Obelisk.lean` imports every module of the core package, so `import Obelisk` gives all of
it. A file at a place that moved into the core package (`Obelisk/...`, `ObeliskV6/Forms/...`,
`Guardrails/Obelisk/...`) is a violation that names the one command that moves it:
`python3 -m tools.obelisk port`.

Every module has exactly one guard file, at the mirror of its path under `Guardrails/` in its own
package (`core/Guardrails/ObeliskV6/Fusion/Ising.lean` for `ObeliskV6.Fusion.Ising`,
`Guardrails/ObeliskV6/Analysis/Bethe.lean` for `ObeliskV6.Analysis.Bethe`). That guard file imports
its module, every public theorem and definition of the module has its own entry in it, there is
no guard file without a module, and `Guardrails.lean` imports exactly the guard files.

The archive (`archive/`, its own Lake package) is outside the layers. It is checked here to
import only Mathlib and its own modules, to be reached whole from its root file, and to have a
guard entry for every public declaration in `archive/ArchiveGuardrails/`. (Lean core counts as
part of the toolchain, as it does for the layers.) No live module may
import it. Exit 0 = clean, 2 = violation.

To change the order, or to let a layer use Mathlib or Physlib, edit LAYERS
in `tools/obelisk/config.py`. That edit is the decision; the diff shows it. A layer that is not
core-only is in the root package.
"""
import json, pathlib, re, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from audit import strip  # drops comments and string contents
from guardgen import decls, missing  # the declarations of a file; the guard entries one lacks
from tools.obelisk import config, tomlsub, unify  # the layer table and the library names, as data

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


def glob_matches(glob: str, mod: str) -> bool:
    """Lake's `Glob.matches`: `A.+` is the submodules of A, `A.*` is A and its submodules."""
    if glob.endswith(".+"):
        return mod.startswith(glob[:-1])
    if glob.endswith(".*"):
        return mod == glob[:-2] or mod.startswith(glob[:-1])
    return mod == glob


def lib_builds(lib: dict, mod: str) -> bool:
    """Lake's `LeanLibConfig.isBuildableModule`: the library claims the module."""
    roots = lib.get("roots", [lib.get("name")])
    globs = lib.get("globs", roots)
    return any(glob_matches(g, mod) for g in globs) or any(
        (mod == r or mod.startswith(r + ".")) and any(glob_matches(g, r) for g in globs)
        for r in roots)


def packages(repo: pathlib.Path, bad: list, core_mods: set, root_mods: set):
    """The two live lakefiles. The core package requires nothing. Each module is claimed by a
    library of its own package and by no library of the other: Lake looks for a module in the
    root package first, so a root library that claimed a core module would hide it."""
    CD = config.CORE_DIR
    tomls = {}
    for folder in (CD, "."):
        lf = repo / folder / "lakefile.toml"
        shown = lf.relative_to(repo).as_posix()
        try:
            tomls[folder] = tomlsub.load(lf)
        except (OSError, ValueError) as e:
            bad.append(f"{shown}: not read: {e}")
            return
    for req in tomls[CD].get("require", []):
        bad.append(f"{CD}/lakefile.toml: requires `{req.get('name')}`; the core package has no "
                   f"`[[require]]`, so that it builds with Lean core alone. Remove the block")
    if tomls[CD].get("buildDir") != config.CORE_BUILD_DIR or "buildDir" in tomls["."]:
        bad.append(f"{CD}/lakefile.toml: `buildDir` must be \"{config.CORE_BUILD_DIR}\" and the root "
                   f"lakefile.toml must set none, so that both packages build into one folder: "
                   f"the prefixes {ROOT} and {GUARD} are split between them, and `lake exe "
                   f"checkdecls`, `lake check` and `lake env lean` find a prefix in one folder only")
    manifest = repo / CD / "lake-manifest.json"
    try:
        listed = [q.get("name") for q in json.loads(manifest.read_text()).get("packages", [])]
    except (OSError, ValueError) as e:
        listed = None
        bad.append(f"{CD}/lake-manifest.json: not read: {e}")
    for name in listed or []:
        bad.append(f"{CD}/lake-manifest.json: lists the package `{name}`; the core package requires nothing")
    if not any(r.get("path") == CD for r in tomls["."].get("require", [])):
        bad.append(f"lakefile.toml: the root package must require the core package by path "
                   f"(`path = \"{CD}\"`)")
    libs = {folder: t.get("lean_lib", []) for folder, t in tomls.items()}
    for own, other, mods in ((CD, ".", core_mods), (".", CD, root_mods)):
        mine = f"{own}/lakefile.toml" if own != "." else "lakefile.toml"
        theirs = f"{other}/lakefile.toml" if other != "." else "lakefile.toml"
        for mod in sorted(mods):
            if not any(lib_builds(lib, mod) for lib in libs[own]):
                bad.append(f"{config.source_of(mod)}: no library in {mine} holds {mod} (add a "
                           f"glob for it to a `[[lean_lib]]` there), so `lake build` does not build it")
            for lib in libs[other]:
                if lib_builds(lib, mod):
                    bad.append(f"{theirs}: library `{lib.get('name')}` claims {mod}, a module of "
                               f"the other package ({config.source_of(mod)}); narrow its roots or globs")
    for folder in (CD, "."):
        for lib in libs[folder]:
            src = repo / folder / lib.get("srcDir", ".")
            for g in lib.get("globs", []):
                if g.endswith((".+", ".*")) and not (src / g[:-2].replace(".", "/")).is_dir():
                    bad.append(f"{folder}/lakefile.toml: library `{lib.get('name')}` has the glob "
                               f"`{g}` and there is no folder for it; `lake build` fails on that")


def main(repo: pathlib.Path) -> int:
    bad, mods = [], {}
    CD = config.CORE_DIR
    core = repo / CD
    rel = lambda f: f.relative_to(repo).as_posix()
    read = lambda f: IMPORT.findall(strip(f.read_text()))

    # A file at a place that moved into the core package. Module names did not change, so a
    # branch cut before the move still builds its files there in its own tree; here they are in
    # no library. One command moves them.
    for top_name in (PRIM, ROOT, GUARD):
        found = [repo / f"{top_name}.lean"] + sorted((repo / top_name).rglob("*"))
        for f in found:
            if f.is_file() and config.moved_path(rel(f)):
                bad.append(f"{rel(f)}: this is where the file was before the core package; it "
                           f"belongs at {config.moved_path(rel(f))}. Run: python3 -m tools.obelisk port")

    # A library whose root file or folder is missing or empty would pass every check below with
    # nothing read, so that is a violation of its own.
    for lib in (ROOT, PRIM, GUARD, config.NAMES_ROOT):
        if not (repo / config.source_of(lib)).is_file():
            bad.append(f"{config.source_of(lib)}: the root file is missing")
    for folder in (f"{CD}/{PRIM}", f"{CD}/{ROOT}", ROOT, f"{CD}/{GUARD}", GUARD):
        if not any((repo / folder).rglob("*.lean")):
            bad.append(f"{folder}/: the folder is missing or holds no .lean file")
    files = [repo / config.source_of(ROOT)] + sorted((core / ROOT).rglob("*.lean")) \
        + sorted((repo / ROOT).rglob("*.lean"))
    for f in files:
        if not f.is_file():
            continue
        mod = config.module_of(rel(f))
        if config.source_of(mod) != rel(f):
            if not config.moved_path(rel(f)):  # a root-package layer under core/
                bad.append(f"{rel(f)}: layer {area(mod)} is not a core-only layer, so it is not in "
                           f"the core package; the file belongs at {config.source_of(mod)}")
            continue
        mods[mod] = read(f)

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

    # The library of the primitives: core-only, self-contained. Its root file is the root of the
    # whole core package: it imports the core-only layers too, and reaches every core module.
    pmods = {}
    for f in [repo / config.source_of(PRIM)] + sorted((core / PRIM).rglob("*.lean")):
        if f.exists():
            pmods[config.module_of(rel(f))] = read(f)
    core_layered = {m for m in mods if config.in_core(m)}
    for mod, imports in pmods.items():
        for imp in imports:
            if mod == PRIM:
                if top(imp) != PRIM and imp not in core_layered:
                    bad.append(f"{config.source_of(PRIM)}: the root file of the core package imports "
                               f"only modules of the core package, not {imp}")
                continue
            if top(imp) != PRIM and top(imp) not in CORE:
                bad.append(f"{mod}: {PRIM} is core-only and self-contained; it imports {imp}")
            if imp.startswith(f"{PRIM}.{READINGS}.") and not mod.startswith(f"{PRIM}.{READINGS}."):
                bad.append(f"{mod}: imports the reading {imp}; only {PRIM}.lean and other readings may")
    pseen, ptodo = set(), [PRIM]
    while ptodo:
        m = ptodo.pop()
        if m in pseen or not (m in pmods or m in core_layered):
            continue
        pseen.add(m)
        ptodo.extend(pmods[m] if m in pmods else mods[m])
    for mod in sorted((set(pmods) | core_layered) - pseen):
        bad.append(f"{mod}: not imported from {config.source_of(PRIM)}, so `import {PRIM}` does not "
                   f"give it; run python3 -m tools.obelisk port (or land the module)")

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

    # The core package stands alone: nothing under core/ imports Mathlib, Physlib or any module
    # outside core/, and every .lean file there is in one of its three libraries.
    n_core = 0
    for f in sorted(core.rglob("*.lean")):
        if ".lake" in f.relative_to(core).parts:
            continue
        n_core += 1
        mod = config.module_of(rel(f))
        if top(mod) not in (PRIM, ROOT, GUARD) or (top(mod) == GUARD and "." not in mod):
            bad.append(f"{rel(f)}: not in a library of the core package ({PRIM}, the core-only "
                       f"layers of {ROOT}, their guard files)")
        for imp in read(f):
            if top(imp) in CORE:
                continue
            if top(imp) in config.HEAVY_LIBS:
                bad.append(f"{rel(f)}: imports {imp}; nothing under {CD}/ imports "
                           f"{' or '.join(config.HEAVY_LIBS)}. A module that needs it belongs in "
                           f"{ROOT}/{[l.name for l in config.LAYERS if not l.core_only][0]}/")
            elif not config.in_core(imp):
                bad.append(f"{rel(f)}: imports {imp}, a module outside {CD}/; the core package "
                           f"imports only its own modules and Lean core")

    # The module the blueprint name check loads imports the two root files and nothing else.
    names_root = repo / config.source_of(config.NAMES_ROOT)
    if names_root.is_file() and sorted(read(names_root)) != sorted([PRIM, ROOT]):
        bad.append(f"{config.source_of(config.NAMES_ROOT)}: must import exactly {PRIM} and {ROOT}, "
                   f"found {read(names_root)}")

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
    gfiles = [g for g in config.guard_files(repo) if not config.moved_path(g)]
    gtext = {}
    for g in gfiles:
        mod = config.guarded_module_of(g)
        if mod not in live:
            if "." not in mod:
                bad.append(f"{g}: a guard file for a whole layer; each module has its own guard "
                           f"file now. Run python3 scripts/split_guards.py to split it")
            else:
                bad.append(f"{g}: a guard file with no module: {mod} does not exist "
                           f"(the guard file of a module is at the mirror of its path)")
            continue
        if g != config.guard_file_of(mod):
            bad.append(f"{g}: the guard file of {mod} belongs in the module's own package, at "
                       f"{config.guard_file_of(mod)}")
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
        src = config.source_of(mod)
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
            bad.append(f"{config.GUARD_AGGREGATOR}: does not import {m}, so the root build does "
                       f"not check the guard file {config.source_of(m)}; run {fix} with its "
                       f"module, or python3 -m tools.obelisk port")
        for m in sorted(set(got) - want):
            bad.append(f"{config.GUARD_AGGREGATOR}: imports {m}, which is not a guard file")
        for m in sorted({m for m in got if got.count(m) > 1}):
            bad.append(f"{config.GUARD_AGGREGATOR}: imports {m} more than once")

    core_mods = set(pmods) | core_layered | {config.module_of(g) for g in gfiles if g.startswith(CD + "/")}
    root_mods = {m for m in mods if not config.in_core(m)} | tmods | {GUARD, config.NAMES_ROOT} \
        | {config.module_of(g) for g in gfiles if not g.startswith(CD + "/")}
    packages(repo, bad, core_mods, root_mods)

    n_arch, n_adecl = archive(repo, bad)
    unify_line = unify.check_into(repo, bad)

    print(f"layers: {PRIM}: {len(pmods)} modules (core-only)")
    print(f"layers: {ROOT}: {len(mods)} modules; order " + " -> ".join(n for n, _ in LAYERS))
    print(f"layers: {CD}/ (the core package): {n_core} .lean files, {len(core_layered)} of them "
          f"modules of the core-only layers; no `require`, no import from outside {CD}/")
    print(f"layers: {GUARD}: {len(gfiles)} guard files, one for each module; {n_decl} public "
          f"declarations read from the source")
    print(f"layers: {config.ARCHIVE_DIR}/ ({ARCHIVE}): {n_arch} modules, {n_adecl} public "
          f"declarations; imports only {', '.join(config.ARCHIVE_MAY_IMPORT)} and its own modules")
    print(f"layers: {unify_line}")
    for b in bad:
        print("  VIOLATION", b)
    print("layers: CLEAN" if not bad else f"layers: {len(bad)} violation(s)")
    return 0 if not bad else 2


if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent.parent
    sys.exit(main(pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here))
