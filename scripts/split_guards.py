#!/usr/bin/env python3
"""Split the guard files that hold a whole layer into one guard file for each module.

  python3 scripts/split_guards.py            do it
  python3 scripts/split_guards.py --dry-run  say what it would do and write nothing

Before: `Guardrails/<Layer>.lean` held the entries of every module of a layer, so every landing
appended to the same few files. After: the guard file of a module is at the mirror of its path
(`Guardrails/ObeliskV6/Fusion/Ising.lean` for `ObeliskV6.Fusion.Ising`), imports that module and
nothing else, and `Guardrails.lean` imports every guard file, sorted.

What it reads: every `.lean` file under `Guardrails/`. A file directly in `Guardrails/` is a
layer file; its sections (`/-! ## Title — `path` -/` or `/-! ## `path` -/`) each name the source
file of one module, and a layer file with no section and one import belongs to that import. A
file deeper down is already the guard file of one module; a section in it whose header names
another module of this repository is moved to that module's guard file. So the script can be run on a tree that
is not split, on one that is, and on one where both kinds stand side by side (a branch that
appended to a layer file, rebased onto the split): the result is the same split tree.

What it writes, for each module: its imports (the module first), the option lines of the file its
entries came from, then its sections in the order they were read (a module's own guard file
first, then the layer files by name), each with its header as it was. An entry that repeats an
earlier one of the same module exactly (same command, same name, same printed text) is dropped;
a section left with no entry is dropped. Nothing else is changed: the printed text of every
entry is copied byte for byte. Then the layer files are deleted and the import block of
`Guardrails.lean` is written again, with the text that states the rules of this layout.

It stops, writing nothing, if a section names a file that is not a module here, if a section
header is in a form it does not read, or if one module holds two entries with the same command
and name and different printed text (one of them is out of date, and the build would fail).
No build is needed. After it: python3 scripts/wall.py, then python3 -m tools.obelisk paths
--write, then the full check.
"""
import collections, pathlib, sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))
from tools.obelisk import config
from tools.obelisk.guardgen import (ANY_SECTION, ENTRY, SECTION, preamble_of, render,
                                    write_aggregator)


def source_exists(repo, mod):
    if mod.split(".")[0] == config.TEST_LIB:
        return (repo / config.TEST_DIR / config.source_of(mod)).is_file()
    return config.guard_file_of(mod) is not None and (repo / config.source_of(mod)).is_file()


def sections_of(text):
    """[(header line or None, body)] of a guard file, after its preamble."""
    marks = list(SECTION.finditer(text))
    out = []
    first = ENTRY.search(text)
    if first and (not marks or first.start() < marks[0].start()):
        out.append((None, text[first.start():marks[0].start() if marks else len(text)]))
    for i, m in enumerate(marks):
        end = marks[i + 1].start() if i + 1 < len(marks) else len(text)
        out.append((m.group(0).rstrip("\n"), text[m.end():end]))
    return out


def chunks_of(body):
    """[(key, text)] for a section body: one chunk for each entry, with any free text that stands
    before it. key = (command, name, printed text). Free text after the last entry is a chunk
    with key None."""
    out, at = [], 0
    for m in ENTRY.finditer(body):
        end = body.find("\n", m.end())
        end = len(body) if end < 0 else end
        free = body[at:m.start()].strip("\n")
        tail = body[m.end():end]
        text = (free + "\n\n" if free.strip() else "") + body[m.start():end]
        out.append(((m.group(2) + tail.rstrip(), m.group(3), m.group(1)), text))
        at = end
    if body[at:].strip():
        out.append((None, body[at:].strip("\n")))
    return out


def read_tree(repo):
    """({module: {"imports", "context", "sections"}}, entries read, layer files, failures)."""
    mods = collections.OrderedDict()
    n_read, layer_files, failures = 0, [], []
    files = [repo / g for g in config.guard_files(repo)]
    deep = [f for f in files if f.parent != repo / config.GUARD_LIB]
    flat = [f for f in files if f.parent == repo / config.GUARD_LIB]
    for f in deep + flat:
        shown = f.relative_to(repo).as_posix()
        text = f.read_text()
        n_marks = text.count("#guard_msgs")
        if len(ENTRY.findall(text)) != n_marks:
            failures.append(f"{shown}: {n_marks} `#guard_msgs` but {len(ENTRY.findall(text))} "
                            f"entries read; an entry is in a form this script does not read")
            continue
        n_read += n_marks
        for line in ANY_SECTION.findall(text):
            if not SECTION.fullmatch(line + "\n"):
                failures.append(f"{shown}: a section header in a form this script does not read: {line}")
        imports, context = preamble_of(text)
        is_layer_file = f in flat
        if is_layer_file:
            layer_files.append(shown)
        own = None if is_layer_file else config.guarded_module_of(shown)
        for header, body in sections_of(text):
            named = SECTION.fullmatch(header + "\n") if header else None
            named = config.module_of(named.group(2) or named.group(3)) if named else None
            if own and (named in (None, own) or not source_exists(repo, named)):
                mod = own
            elif own:
                # A section for another module of this repository, in this module's guard file:
                # a merge can put it there (git reads the split as a rename of a layer file).
                mod = named
            elif header is None:
                if len(imports) != 1:
                    failures.append(f"{shown}: entries before the first section header, and the "
                                    f"file has {len(imports)} imports, so their module is not known")
                    continue
                mod = imports[0]
            else:
                mod = named
            if not source_exists(repo, mod):
                failures.append(f"{shown}: the section `{header}` is for {mod}, which is not a "
                                f"module of this repository")
                continue
            d = mods.setdefault(mod, {"imports": [mod], "context": [], "sections": []})
            if own == mod:  # a module's own guard file keeps the imports it has
                d["imports"] += [i for i in imports if i not in d["imports"]]
            d["context"] += [l for l in context if l not in d["context"]]
            d["sections"].append((header, chunks_of(body), shown))
    return mods, n_read, layer_files, failures


def merge(mods):
    """({module: text of its guard file}, repeats dropped, failures)."""
    out, repeats, failures = {}, [], []
    for mod, d in mods.items():
        seen, by_name, parts = set(), {}, []
        for header, chunks, shown in d["sections"]:
            kept = []
            for key, text in chunks:
                if key is None:
                    kept.append(text)
                    continue
                if key in seen:
                    repeats.append((mod, key[0], key[1]))
                    continue
                other = by_name.get(key[:2])
                if other is not None and other != key[2]:
                    failures.append(f"{mod}: two entries `{key[0]} {key[1]}` with different printed "
                                    f"text (the second is in {shown}); remove the one out of date")
                seen.add(key)
                by_name[key[:2]] = key[2]
                kept.append(text)
            if kept:
                parts.append(((header + "\n\n") if header else "") + "\n\n".join(kept))
        out[mod] = render(mod, "\n\n".join(parts), d["imports"], d["context"])
    return out, repeats, failures


def main(argv):
    dry = "--dry-run" in argv
    repo = REPO
    mods, n_read, layer_files, failures = read_tree(repo)
    texts, repeats, more = merge(mods)
    failures += more
    if failures:
        for f in failures:
            print("  STOPPED", f)
        print(f"split_guards: {len(failures)} problem(s); nothing written")
        return 2
    n_after = sum(t.count("#guard_msgs") for t in texts.values())
    changed = 0
    for mod, text in texts.items():
        g = repo / config.guard_file_of(mod)
        if not g.is_file() or g.read_text() != text:
            changed += 1
            if not dry:
                g.parent.mkdir(parents=True, exist_ok=True)
                g.write_text(text)
    if not dry:
        for shown in layer_files:
            (repo / shown).unlink()
    agg = False if dry else write_aggregator(repo, standard_text=True)
    print(f"split_guards: {n_read} entries read from {len(layer_files)} layer file(s) and "
          f"{len(config.guard_files(repo)) if dry else len(texts)} file(s) in all")
    print(f"split_guards: {len(texts)} modules, {n_after} entries written, {len(repeats)} exact "
          f"repeat(s) dropped")
    for mod, cmd, name in repeats[:20]:
        print(f"  repeat dropped: {cmd} {name}  ({mod})")
    if len(repeats) > 20:
        print(f"  ... and {len(repeats) - 20} more")
    print(f"split_guards: {changed} guard file(s) {'would be ' if dry else ''}written or changed, "
          f"{len(layer_files)} layer file(s) {'would be ' if dry else ''}deleted, "
          f"{config.GUARD_AGGREGATOR} {'changed' if agg else 'not changed'}")
    if n_read != n_after + len(repeats):
        print(f"split_guards: FAILED: {n_read} read but {n_after} written + {len(repeats)} dropped")
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
