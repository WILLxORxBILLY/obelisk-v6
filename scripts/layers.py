#!/usr/bin/env python3
"""Import-order check for the v6 root (no build needed).

Two libraries. `Obelisk` holds the locked primitives, v5's geometry and the theorems about
them; every module in it imports only `Obelisk.*` and Lean core. The root `ObeliskV6` is a
stack of layers. A module in one layer may import
only its own layer and the layers before it. A layer marked core-only may
import nothing outside the root except Lean core (`Init`, `Std`, `Lean`), so
"Lean core only" is a checked property of the layer, not a sentence in a file
header. Every module is imported by its layer's file in `Guardrails/`, and every public
theorem and definition in it has its own entry there. Exit 0 = clean, 2 = violation.

To change the order, or to let a layer use Mathlib or Physlib, edit LAYERS
below. That edit is the decision; the diff shows it.
"""
import pathlib, re, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from audit import strip  # drops comments and string contents
from guardgen import decls, missing  # the declarations of a file; the guard entries one lacks

ROOT = "ObeliskV6"

# (layer, core_only), in import order: earlier layers know nothing of later ones.
LAYERS = [
    ("Sums",     True),   # finite sums over Nat and Fin n
    ("Cocycles", True),   # cochains, coboundaries, loop sums
    ("Forms",    True),   # quadratic forms, Lagrangian subgroups
    ("Fusion",   True),   # fusion rings, units, gradings, group rings
    ("Tables",   True),   # tables, totals, permanents
    ("Cited",    True),   # facts taken from papers, as `def ... : Prop`; never an axiom
    ("Bridges",  True),   # statements that join layers; may take a Cited fact as a hypothesis
    ("Analysis", False),  # real analysis on Mathlib (logarithms, the Bethe permanent); may import
                          # Mathlib, Physlib, `Obelisk` and every layer above
]
# The library of the primitives. Core-only; imports nothing from the root.
PRIM = "Obelisk"
# Under PRIM, modules in this folder add something the primitives do not give (a distance, a
# Hamiltonian) and say so. Nothing else in PRIM may import them.
READINGS = "Readings"
# Layers of the root that may import PRIM. Each such module says what it chooses in order to
# join the two libraries.
MAY_IMPORT_PRIM = {"Bridges", "Analysis"}
# Not layers: nothing in a layer may import these.
OUTSIDE = {"Smoke"}        # dependency smoke test; may import Physlib and Mathlib
CORE = ("Init", "Std", "Lean")
GUARD = "Guardrails"       # Guardrails.lean and Guardrails/<Layer>.lean; imported by nothing

IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»]+)", re.M)
ORDER = {name: i for i, (name, _) in enumerate(LAYERS)}
CORE_ONLY = {name for name, core in LAYERS if core}


def top(mod: str) -> str:
    return mod.split(".")[0]


def area(mod: str):
    """The layer (or OUTSIDE name) a root module belongs to; None for the root itself."""
    parts = mod.split(".")
    return parts[1] if len(parts) > 1 else None


def main(repo: pathlib.Path) -> int:
    bad, mods = [], {}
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
            bad.append(f"{mod}: '{a}' is not a declared layer (see LAYERS in scripts/layers.py)")
            continue
        for imp in imports:
            if top(imp) == GUARD:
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

    # Guardrails: one file for each layer, importing only that layer; nothing unguarded.
    guarded = set()
    for f in sorted((repo / GUARD).glob("*.lean")) if (repo / GUARD).is_dir() else []:
        a = f.stem
        imports = IMPORT.findall(strip(f.read_text()))
        if a == PRIM:
            for imp in imports:
                if top(imp) != PRIM:
                    bad.append(f"{GUARD}.{a}: imports {imp}; it may import only {PRIM}.* modules")
                guarded.add(imp)
            continue
        if a not in ORDER and a not in OUTSIDE:
            bad.append(f"{GUARD}.{a}: '{a}' is not a declared layer")
        for imp in imports:
            if top(imp) != ROOT or area(imp) != a:
                bad.append(f"{GUARD}.{a}: imports {imp}; it may import only {ROOT}.{a} modules")
            guarded.add(imp)
    for mod in sorted(m for m in mods if area(m) is not None and m not in guarded):
        bad.append(f"{mod}: not imported by {GUARD}/{area(mod)}.lean, so nothing locks its results")
    for mod in sorted(m for m in pmods if m != PRIM and m not in guarded):
        bad.append(f"{mod}: not imported by {GUARD}/{PRIM}.lean, so nothing locks its results")
    # Every public declaration of a guarded module has its own entry in that guard file: a
    # theorem its `#print axioms` and `#check`, a definition its `#print` (or `#print equations`).
    # Read from the source with guardgen's parser, so a declaration it cannot read is a violation
    # too. Not covered: `instance`, and anything a macro or `deriving` generates.
    n_decl, gtext = 0, {}
    for mod in sorted(m for m in set(mods) | set(pmods) if m in guarded):
        layer = PRIM if top(mod) == PRIM else area(mod)
        if layer in OUTSIDE:
            continue  # the smoke test is not a result
        if layer not in gtext:
            gtext[layer] = (repo / GUARD / f"{layer}.lean").read_text()
        src = mod.replace(".", "/") + ".lean"
        found, unread = decls(repo / src)
        for ln, line in unread:
            bad.append(f"{src}:{ln}: a declaration in a form the guard check does not read: {line}")
        for kind, full in found:
            n_decl += 1
            for cmd in missing(kind, full, gtext[layer]):
                bad.append(f"{full} ({kind}, {src}): no `{cmd}` entry in {GUARD}/{layer}.lean; "
                           f"run scripts/guardgen.py {GUARD}/{layer}.lean {mod}")
    agg = repo / f"{GUARD}.lean"
    if agg.exists():
        want = sorted(f"{GUARD}.{f.stem}" for f in (repo / GUARD).glob("*.lean"))
        got = sorted(IMPORT.findall(strip(agg.read_text())))
        if got != want:
            bad.append(f"{GUARD}: must import exactly {want}, found {got}")

    print(f"layers: {PRIM}: {len(pmods)} modules (core-only)")
    print(f"layers: {ROOT}: {len(mods)} modules; order " + " -> ".join(n for n, _ in LAYERS))
    print(f"layers: {GUARD}: {n_decl} public declarations read from the source")
    for b in bad:
        print("  VIOLATION", b)
    print("layers: CLEAN" if not bad else f"layers: {len(bad)} violation(s)")
    return 0 if not bad else 2


if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent.parent
    sys.exit(main(pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here))
