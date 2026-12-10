"""Say where a new module belongs: its package, its folder, its root files and its own guard file."""
import re

from . import config


def describe(area):
    if area == config.BASE_LIB:
        lib = config.BASE_LIB
        folder = f"{config.CORE_DIR}/{config.BASE_LIB}/"
        notes = [f"Lean core only; imports nothing outside {config.BASE_LIB}.",
                 f"A module that adds a law, a measure or a chart goes in "
                 f"{folder}{config.READINGS}/ and says so in its header."]
    else:
        lib, folder = config.LAYERED_LIB, config.layer_paths(area)[1] + "/"
        layer = next((l for l in config.LAYERS if l.name == area), None)
        if layer is None:
            notes = ["Not a layer: no layer may import it."]
        else:
            names = config.layer_names()
            before = names[:names.index(area)]
            notes = [layer.about + ".",
                     "Lean core only." if layer.core_only else "May import Mathlib and Physlib.",
                     "May import: its own layer" + (", " + ", ".join(before) if before else "")
                     + (f", {config.BASE_LIB}" if area in config.MAY_IMPORT_BASE else "") + "."]
    example = f"{lib}.{area}.Name" if lib != area else f"{lib}.Name"
    core = config.in_core(example)
    print(f"package:    " + (f"core ({config.CORE_DIR}/, no Mathlib)" if core
                             else "root (may import Mathlib, Physlib and the core package)"))
    print(f"folder:     {folder}")
    print(f"root file:  {', '.join(config.root_files_of(example))}  (must import the module; "
          f"`land` adds the line)")
    print(f"guard file: {config.guard_file_of(example)}  (its own; `land` makes it)")
    for n in notes:
        print(f"note:       {n}")
    print(f"land it:    python3 -m tools.obelisk land {example} --rebase")


def run(words):
    query = " ".join(words).strip()
    if not query:
        print("layers, in import order:")
        print(f"  {config.BASE_LIB:9} the locked invariants and theorems about them (Lean core only)")
        for l in config.LAYERS:
            print(f"  {l.name:9} {l.about}")
        return 0
    areas = [config.BASE_LIB] + config.layer_names() + sorted(config.OUTSIDE)
    # A module name or a path.
    as_module = query[:-len(".lean")].replace("/", ".") if query.endswith(".lean") else query
    area = config.area_of(as_module) if config.guard_file_of(as_module) else None
    if area is None:
        exact = [a for a in areas if a.lower() == query.lower()]
        if exact:
            area = exact[0]
    if area:
        describe(area)
        return 0
    # A description: score each layer by the words it shares with the layer's name and notes.
    asked = set(re.findall(r"[a-z]{3,}", query.lower()))
    text = {l.name: f"{l.name} {l.about}".lower() for l in config.LAYERS}
    text[config.BASE_LIB] = "obelisk invariants locked plus minus order readings core"
    scores = {a: sum(1 for w in asked if w in t or w.rstrip("s") in t) for a, t in text.items()}
    best = max(scores.values())
    if best == 0:
        print(f"where: nothing in the layer table matches '{query}'. The layers are:")
        return run([]) or 2
    for a in [a for a in areas if scores.get(a) == best]:
        describe(a)
        print()
    return 0
