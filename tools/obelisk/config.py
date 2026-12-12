"""The layout of the repository, as data.

Every tool reads the libraries, the layer order and the guard files from here. A later change of
layout edits this file and nothing else. Standard library only; Python 3.9.
"""
import pathlib
from collections import namedtuple

REPO = pathlib.Path(__file__).resolve().parent.parent.parent

# Two live Lake packages. The core package is in CORE_DIR: package `obelisk`, no `require`, Lean
# core only. It holds the library of the invariants, the core-only layers of the layered library
# and the guard files of both. The root package (the repository root) requires the core package by
# path and holds the layers that may import Mathlib and Physlib, their guard files, the smoke test
# and the blueprint. Module names do not say which package a module is in: `in_core` does.
CORE_DIR = "core"
# `buildDir` in the core package's lakefile.toml: the root package's build folder, seen from
# CORE_DIR. One module prefix (`ObeliskV6`, `Guardrails`) is split between the two packages, and
# Lean's search path finds all modules with one first name in one folder, so both packages build
# into the same one. `scripts/layers.py` checks the line is there.
CORE_BUILD_DIR = "../.lake/build"

# The library of the locked invariants and the theorems about them. Lean core only; its modules
# import nothing from the layered library. Root file: core/Obelisk.lean, the one module another
# repository imports: it imports every module of the core package (the core-only layers too).
BASE_LIB = "Obelisk"
# Under BASE_LIB, modules in this folder add something the invariants do not give (a distance, a
# Hamiltonian) and say so. Nothing else in BASE_LIB may import them.
READINGS = "Readings"
# The layered library. Its core-only layers are in the core package, the others in the root
# package. Root file: ObeliskV6.lean, in the root package; it imports every layer.
LAYERED_LIB = "ObeliskV6"
# The guard modules. One guard file for each module, at the mirror path inside the module's own
# package: the guard file of `ObeliskV6.Fusion.Ising` is core/Guardrails/ObeliskV6/Fusion/Ising.lean,
# and the guard file of `ObeliskV6.Analysis.Bethe` is Guardrails/ObeliskV6/Analysis/Bethe.lean.
# The guard module of `X` is `Guardrails.X` in both packages. Guardrails.lean (root package)
# imports every one of them and is generated. Nothing else imports a guard module.
GUARD_LIB = "Guardrails"
GUARD_AGGREGATOR = "Guardrails.lean"
# The root-package module the blueprint name check loads (`lake exe checkdecls` imports the roots
# of the root package's libraries): it imports the two root files and nothing else.
NAMES_ROOT = "BlueprintNames"

Layer = namedtuple("Layer", "name core_only about")

# In import order: an earlier layer knows nothing of a later one. `core_only` means the layer may
# import nothing outside the layered library except Lean core.
LAYERS = [
    Layer("Sums",     True,  "finite sums over Nat and Fin n"),
    Layer("Cocycles", True,  "cochains, coboundaries, loop sums"),
    Layer("Forms",    True,  "quadratic forms, Lagrangian subgroups"),
    Layer("Fusion",   True,  "fusion rings, units, gradings, group rings"),
    Layer("Tables",   True,  "tables, totals, permanents"),
    Layer("Cited",    True,  "facts taken from papers, as `def ... : Prop`; never an axiom"),
    Layer("Bridges",  True,  "statements that join layers; may take a Cited fact as a hypothesis"),
    Layer("Analysis", False, "real analysis on Mathlib (logarithms, the Bethe permanent); may "
                             "import Mathlib, Physlib, `Obelisk` and every layer above"),
]
# Layers of the layered library that may import BASE_LIB.
MAY_IMPORT_BASE = {"Bridges", "Analysis"}
# Folders of the layered library that are not layers: no layer may import them. None today.
OUTSIDE = set()
# The dependency smoke test: a library of the root package, in its own folder. Not a result and
# not a layer; it may import Physlib and Mathlib. Its guard files are under Guardrails/Smoke/.
TEST_LIB = "Smoke"
TEST_DIR = "test"
LEAN_CORE = ("Init", "Std", "Lean")

# Libraries outside this repository that only a layer with `core_only = False` may import. A
# module of such a layer whose imports, followed through the repository's own modules, reach
# none of these does not need that layer (`python3 -m tools.obelisk lowest`).
HEAVY_LIBS = ("Mathlib", "Physlib")

# The archive: the Lean of obelisk v1 and obelisk-v3. Its own Lake package in ARCHIVE_DIR, kept
# checked (`python3 -m tools.obelisk gate archive`), outside the live build. Its library imports
# only Mathlib and its own modules; nothing in the live libraries imports it. One guard file
# for each part: ARCHIVE_DIR/ARCHIVE_GUARD_LIB/<part>.lean. Its results are listed in
# ARCHIVE_WALL, not in WALL.md.
ARCHIVE_DIR = "archive"
ARCHIVE_LIB = "ObeliskArchive"
ARCHIVE_GUARD_LIB = "ArchiveGuardrails"
ARCHIVE_PARTS = [("V1", "the Lean of obelisk v1"), ("V3", "the Lean of obelisk-v3")]
ARCHIVE_MAY_IMPORT = ("Mathlib",)
ARCHIVE_WALL = "archive/PROVED-archive.md"

# Where the closed routes are recorded (`python3 -m tools.obelisk closed`). Each entry: the
# name of the part of the record, the text that begins the line opening it, and the kind of
# item ("bullet": top-level `- ` items up to the next heading; "numbered": the run of `1. `
# items that follows the opening line). The record itself stays in CLOSED_FILE.
CLOSED_FILE = "OPEN.md"
CLOSED_SECTIONS = [
    {"name": "grid",    "opens": "- **Proved mathematical obstructions", "items": "numbered"},
    {"name": "general", "opens": "### Obstructions already found",       "items": "bullet"},
]
# A title is this many words, in bold, ending with a full stop: `**<title>.** <text>`.
CLOSED_TITLE_WORDS = (3, 8)

# Folders whose .lean files the source audit scans: the live libraries in both packages, the
# smoke test and the archive.
SOURCE_ROOTS = [f"{CORE_DIR}/{BASE_LIB}", f"{CORE_DIR}/{LAYERED_LIB}", LAYERED_LIB, TEST_DIR,
                f"{ARCHIVE_DIR}/{ARCHIVE_LIB}"]

# The file whose bytes are locked, and the file that holds its hash.
LOCKED_FILE = f"{CORE_DIR}/Obelisk/Primitives.lean"
LOCK_HASH_FILE = "scripts/primitives.sha256"

# Three Lake packages: the root one, the core one and the archive. Each entry: the folder of the
# package, and the [leanOptions] block its lakefile.toml must hold, exactly. `lean-toolchain`
# must exist in each folder, with the same bytes in all of them. A package with `same_revs_as`
# must pin every dependency it shares with that package at the same revision, in its
# lake-manifest.json and in each `rev` of its lakefile.toml. A package with `no_require` must
# have no `[[require]]` in its lakefile.toml and no package in its lake-manifest.json.
PACKAGES = [
    {"dir": ".", "leanOptions": {"autoImplicit": False, "relaxedAutoImplicit": False}},
    {"dir": CORE_DIR, "leanOptions": {"autoImplicit": False, "relaxedAutoImplicit": False},
     "no_require": True},
    {"dir": ARCHIVE_DIR, "leanOptions": {"autoImplicit": False, "relaxedAutoImplicit": False},
     "same_revs_as": "."},
]

# Documents the vocabulary scan reads (globs from the repo root).
PROSE = ["README.md", "AGENTS.md", "OPEN.md", "SCAFFOLD.md", "lemmas/*.md"]
VOCABULARY_FILE = "ontology/vocabulary.toml"
PATHS_BASELINE = "tools/obelisk/data/paths.baseline"
ISLANDS_BASELINE = "tools/obelisk/data/islands.baseline"
BRIDGES_CHOICE_BASELINE = "tools/obelisk/data/bridges_choice.baseline"
BRIDGES_GROUNDING_BASELINE = "tools/obelisk/data/bridges_grounding.baseline"
DUP_STRUCTS_BASELINE = "tools/obelisk/data/dup_structs.baseline"
DUP_HELPERS_BASELINE = "tools/obelisk/data/dup_helpers.baseline"
VOCAB_BASELINE = "tools/obelisk/data/vocab.baseline"
OPEN_PROP_BRIDGES_BASELINE = "tools/obelisk/data/open_prop_bridges.baseline"


def layer_names():
    return [layer.name for layer in LAYERS]


def core_layer_names():
    return [layer.name for layer in LAYERS if layer.core_only]


def library_of(module):
    """The library a module belongs to (its first name), or None if it is in neither library."""
    top = module.split(".")[0]
    return top if top in (BASE_LIB, LAYERED_LIB) else None


def area_of(module):
    """BASE_LIB for a module of the base library; the layer (or OUTSIDE folder) for a module of
    the layered library; None for a root file or a module of neither library."""
    parts = module.split(".")
    if parts[0] == BASE_LIB:
        return BASE_LIB if len(parts) > 1 else None
    if parts[0] == LAYERED_LIB and len(parts) > 1:
        return parts[1]
    return None


def in_core(module):
    """True if the module is in the core package: the base library (its root file too), a
    core-only layer of the layered library, or the guard module of one of those."""
    parts = module.split(".")
    if parts[0] == GUARD_LIB:
        return len(parts) > 1 and in_core(".".join(parts[1:]))
    if parts[0] == BASE_LIB:
        return True
    return parts[0] == LAYERED_LIB and len(parts) > 1 and parts[1] in core_layer_names()


def source_of(module):
    """Path, from the repo root, of the file that holds a module: under CORE_DIR for a module of
    the core package, under TEST_DIR for the smoke test, at the root for the rest."""
    path = module.replace(".", "/") + ".lean"
    if in_core(module):
        return f"{CORE_DIR}/{path}"
    if module.split(".")[0] == TEST_LIB:
        return f"{TEST_DIR}/{path}"
    return path


def module_of(path):
    """The module name of a .lean path given from the repo root, or from the folder of its
    package (guard files written before the core package name `Obelisk/Apex.lean`)."""
    path = str(path)
    for folder in (CORE_DIR, TEST_DIR):
        if path.startswith(folder + "/"):
            path = path[len(folder) + 1:]
            break
    return path[:-len(".lean")].replace("/", ".")


def guard_file_of(module):
    """Path (from the repo root) of the guard file that locks a module's results, or None. It is
    the mirror path inside the module's own package: <package>/GUARD_LIB/<the module's path>."""
    if module.split(".")[0] == TEST_LIB:
        return source_of(guard_module_of(module)) if "." in module else None
    area = area_of(module)
    if area is None or (area != BASE_LIB and area not in layer_names() and area not in OUTSIDE):
        return None
    return source_of(guard_module_of(module))


def guard_module_of(module):
    """The guard module of a module: the same name under GUARD_LIB, in either package."""
    return f"{GUARD_LIB}.{module}"


def guarded_module_of(guard_path):
    """The module a guard file is for, from the guard file's path given from the repo root."""
    return module_of(guard_path)[len(GUARD_LIB) + 1:]


def guard_dirs():
    """The folders that hold guard files, from the repo root: the core package's, then the root's."""
    return [f"{CORE_DIR}/{GUARD_LIB}", GUARD_LIB]


def guard_files(repo=None):
    """Every guard file of the two live packages, as paths from the repo root, in the order of
    their module names (the order of the import lines of GUARD_AGGREGATOR)."""
    repo = pathlib.Path(repo) if repo else REPO
    found = [f.relative_to(repo).as_posix() for d in guard_dirs() for f in (repo / d).rglob("*.lean")]
    return sorted(found, key=lambda g: module_of(g).replace(".", "/") + ".lean")


def root_file_of(module_or_lib):
    """Path of the root file of the library a module belongs to (or of the library named)."""
    lib = library_of(module_or_lib)
    return source_of(lib) if lib else None


def root_files_of(module):
    """Paths of the root files that must import the module. A module of the layered library is
    imported by LAYERED_LIB's root file, whichever package it is in. A module of the core package
    is imported by BASE_LIB's root file, so that `import Obelisk` gives the whole core package."""
    lib = library_of(module)
    if lib is None:
        return []
    out = [source_of(lib)]
    if lib != BASE_LIB and in_core(module):
        out.append(source_of(BASE_LIB))
    return out


def layer_paths(layer):
    """(file, folder) a layer of the layered library may occupy, from the repo root."""
    base = f"{CORE_DIR}/{LAYERED_LIB}" if layer in core_layer_names() else LAYERED_LIB
    return f"{base}/{layer}.lean", f"{base}/{layer}"


def moved_path(path):
    """Where a path that predates the core package is now, or None if the path is not one of the
    places that moved. The places: `Obelisk.lean`, `Obelisk/`, the core-only layers under
    `ObeliskV6/`, and the guard files of those under `Guardrails/`. This is the whole move, as a
    rule on paths; `python3 -m tools.obelisk port` and `scripts/layers.py` both read it."""
    path = str(path)
    parts = path.split("/")
    if parts[0] == GUARD_LIB and len(parts) > 1:
        inner = moved_path("/".join(parts[1:]))
        return f"{CORE_DIR}/{GUARD_LIB}/{inner[len(CORE_DIR) + 1:]}" if inner else None
    if path == f"{BASE_LIB}.lean" or (parts[0] == BASE_LIB and len(parts) > 1):
        return f"{CORE_DIR}/{path}"
    if parts[0] == LAYERED_LIB and len(parts) > 1:
        first = parts[1][:-len(".lean")] if len(parts) == 2 and parts[1].endswith(".lean") else parts[1]
        if first in core_layer_names() and (len(parts) > 2 or parts[1].endswith(".lean")):
            return f"{CORE_DIR}/{path}"
    return None
