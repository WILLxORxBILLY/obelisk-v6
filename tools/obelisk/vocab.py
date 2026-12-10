"""Count retired words in the prose documents. Warning only: this never fails a gate.

The word list is read from `ontology/vocabulary.toml` if that file exists:

  [[word]]
  name = "apex"
  pattern = '\\bapex\\b'     # a Python regular expression, matched without regard to case
  scope = "prose"            # "prose": every line outside code fences; "heading": heading lines

Otherwise the built-in list below is used.
"""
import re

from . import config, tomlsub

DEFAULT = [
    {"name": "cone as the subject of a heading", "pattern": r"\bcones?\b", "scope": "heading"},
    {"name": "apex",       "pattern": r"\bapex\b",        "scope": "prose"},
    {"name": "45°",        "pattern": r"45\s*°",          "scope": "prose"},
    {"name": "wall",       "pattern": r"\bwalls?\b",      "scope": "prose"},
    {"name": "interface",  "pattern": r"\binterfaces?\b", "scope": "prose"},
    {"name": "primitives", "pattern": r"\bprimitives?\b", "scope": "prose"},
]


def words():
    f = config.REPO / config.VOCABULARY_FILE
    if f.is_file():
        return tomlsub.load(f).get("word", []), config.VOCABULARY_FILE
    return DEFAULT, "the built-in list"


def prose_lines(text):
    """(line number, line, is a heading) for each line outside ``` fences, inline code removed."""
    fenced = False
    for ln, line in enumerate(text.splitlines(), 1):
        if line.lstrip().startswith("```"):
            fenced = not fenced
            continue
        if not fenced:
            yield ln, re.sub(r"`[^`]*`", " ", line), line.lstrip().startswith("#")


def run(verbose=False):
    wordlist, source = words()
    files = sorted({f for g in config.PROSE for f in config.REPO.glob(g) if f.is_file()})
    total = {w["name"]: 0 for w in wordlist}
    per_file = {}
    for f in files:
        rel = str(f.relative_to(config.REPO))
        for ln, line, heading in prose_lines(f.read_text()):
            for w in wordlist:
                if w.get("scope", "prose") == "heading" and not heading:
                    continue
                n = len(re.findall(w["pattern"], line, re.I))
                if n:
                    total[w["name"]] += n
                    per_file.setdefault(rel, {}).setdefault(w["name"], []).append(ln)
    print(f"vocab: {len(files)} documents, words from {source} (warnings only)")
    for name, n in total.items():
        print(f"  {n:5d}  {name}")
    if verbose:
        for rel, hits in per_file.items():
            for name, lns in hits.items():
                print(f"  {rel}: {name}: lines {', '.join(map(str, lns))}")
    print(f"vocab: {sum(total.values())} use(s) of retired words; not a failure in this stage")
    return 0
