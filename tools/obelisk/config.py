"""The layout of the repository, as data.

Every tool reads the libraries, the layer order and the guard files from here. A later change of
layout edits this file and nothing else. Standard library only; Python 3.9.
"""
import pathlib
from collections import namedtuple

REPO = pathlib.Path(__file__).resolve().parent.parent.parent

# The library of the locked invariants and the theorems about them. Lean core only; it imports
# nothing from the layered library. Root file: Obelisk.lean.
BASE_LIB = "Obelisk"
# Under BASE_LIB, modules in this folder add something the invariants do not give (a distance, a
# Hamiltonian) and say so. Nothing else in BASE_LIB may import them.
READINGS = "Readings"
# The layered library. Root file: ObeliskV6.lean.
LAYERED_LIB = "ObeliskV6"
# The guard library: Guardrails.lean and Guardrails/<Layer>.lean. Nothing imports it.
GUARD_LIB = "Guardrails"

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
# Folders of the layered library that are not layers: no layer may import them.
OUTSIDE = {"Smoke"}  # dependency smoke test; may import Physlib and Mathlib
LEAN_CORE = ("Init", "Std", "Lean")

# Libraries outside this repository that only a layer with `core_only = False` may import. A
# module of such a layer whose imports, followed through the repository's own modules, reach
# none of these does not need that layer (`python3 -m tools.obelisk lowest`).
HEAVY_LIBS = ("Mathlib", "Physlib")
# Folders that hold the archive, by layer: kept and built, not live, and left out of `lowest`.
ARCHIVE = {"Analysis": ("V1", "V3")}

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

# Folders whose .lean files the source audit scans.
SOURCE_ROOTS = [BASE_LIB, LAYERED_LIB]

# The file whose bytes are locked, and the file that holds its hash.
LOCKED_FILE = "Obelisk/Primitives.lean"
LOCK_HASH_FILE = "scripts/primitives.sha256"

# One Lake package today. Each entry: the folder of the package, and the [leanOptions] block its
# lakefile.toml must hold, exactly. `lean-toolchain` must exist in each folder.
PACKAGES = [
    {"dir": ".", "leanOptions": {"autoImplicit": False, "relaxedAutoImplicit": False}},
]

# Documents the vocabulary scan reads (globs from the repo root).
PROSE = ["README.md", "AGENTS.md", "OPEN.md", "SCAFFOLD.md", "lemmas/*.md"]
VOCABULARY_FILE = "ontology/vocabulary.toml"
PATHS_BASELINE = "tools/obelisk/data/paths.baseline"


def layer_names():
    return [layer.name for layer in LAYERS]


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


def guard_file_of(module):
    """Path (from the repo root) of the guard file that locks a module's results, or None."""
    area = area_of(module)
    if area is None or (area != BASE_LIB and area not in layer_names() and area not in OUTSIDE):
        return None
    return f"{GUARD_LIB}/{area}.lean"


def guard_module_of(module):
    path = guard_file_of(module)
    return path[:-len(".lean")].replace("/", ".") if path else None


def root_file_of(module):
    """Path of the root file that must import the module so that `lake build` reaches it."""
    lib = library_of(module)
    return f"{lib}.lean" if lib else None


def source_of(module):
    return module.replace(".", "/") + ".lean"


def module_of(path):
    """The module name of a .lean path given from the repo root."""
    return str(path)[:-len(".lean")].replace("/", ".")
