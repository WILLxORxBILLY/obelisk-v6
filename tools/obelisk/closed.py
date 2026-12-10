"""The closed routes, read from the record in OPEN.md.

  python3 -m tools.obelisk closed                 every closed route: number, title, line, scripts cited
  python3 -m tools.obelisk closed <words>         the routes whose title or text holds every word
                                                  (no regard to case), with the full text
  python3 -m tools.obelisk closed --json [...]    the same, as JSON
  python3 -m tools.obelisk closed --check         exit 2 if an item lacks its bold title

A closed route is one item in one of the parts of `config.CLOSED_FILE` that
`config.CLOSED_SECTIONS` names. Its first line has the form `- **<title>.** <text>` (or
`1. **<title>.** <text>` in a numbered part); the title is three to eight words that name what
was tried. The record is that file and nothing else: this module reads it and writes nothing.
"""
import json, re

from . import config

BULLET = re.compile(r"^- (.*)$")
NUMBERED = re.compile(r"^\s+(\d+)\. (.*)$")
TITLE = re.compile(r"^\*\*([^*`]+?)\.\*\* (\S.*)$")
CITED = re.compile(r"`([^`]+)`")


def default_file():
    return config.REPO / config.CLOSED_FILE


def items_of(lines, section):
    """(first line number, lines of the item with the list mark removed from the first) for each
    item of one part of the record."""
    start = next((i for i, l in enumerate(lines) if l.lstrip().startswith(section["opens"])), None)
    if start is None:
        return None
    out, i = [], start + 1
    if section["items"] == "numbered":
        while i < len(lines) and NUMBERED.match(lines[i]):
            out.append((i + 1, [NUMBERED.match(lines[i]).group(2)]))
            i += 1
        return out
    while i < len(lines) and not lines[i].startswith("#"):
        m = BULLET.match(lines[i])
        if m:
            out.append((i + 1, [m.group(1)]))
        elif out and lines[i].strip():
            out[-1][1].append(lines[i].strip())
        i += 1
    return out


def cited_scripts(text):
    """Names in backticks that end in `.py` or begin with `check_`, in the order first cited."""
    out = []
    for name in CITED.findall(text):
        if (name.endswith(".py") or name.split("/")[-1].startswith("check_")) and name not in out:
            out.append(name)
    return out


def read(path=None):
    """(routes, problems). A route is a dict: number, section, line, title, text, cites."""
    path = path or default_file()
    lines = path.read_text().splitlines()
    lo, hi = config.CLOSED_TITLE_WORDS
    routes, problems = [], []
    for section in config.CLOSED_SECTIONS:
        items = items_of(lines, section)
        if not items:
            problems.append(f"{path.name}: no items found under the line that begins "
                            f"'{section['opens']}'")
            continue
        for line, body in items:
            m = TITLE.match(body[0])
            title = m.group(1) if m else None
            if m is None:
                problems.append(f"{path.name}:{line}: the item does not begin "
                                f"`**<title>.** <text>`: {body[0][:60]}")
            elif not lo <= len(title.split()) <= hi:
                problems.append(f"{path.name}:{line}: the title has {len(title.split())} words; "
                                f"it must have {lo} to {hi}: {title}")
            text = " ".join([m.group(2) if m else body[0]] + body[1:])
            routes.append({"number": len(routes) + 1, "section": section["name"], "line": line,
                           "title": title, "text": text, "cites": cited_scripts(text)})
    return routes, problems


def matches(route, words):
    hay = f"{route['title'] or ''} {route['text']}".lower()
    return all(w.lower() in hay for w in words)


def check(path=None):
    routes, problems = read(path)
    for p in problems:
        print(f"  VIOLATION {p}")
    print(f"closed: {len(routes)} closed routes read, {len(problems)} without a title in the "
          f"form `**<title>.** <text>`")
    print("closed: CLEAN" if not problems else "closed: FAILED")
    return 0 if not problems else 2


def run(args):
    args = list(args)
    path = None
    if "--file" in args:  # read another copy of the record (used to test the check)
        i = args.index("--file")
        if i + 1 >= len(args):
            print(__doc__)
            return 2
        path = config.REPO.joinpath(args[i + 1])
        del args[i:i + 2]
    if "--check" in args:
        return check(path)
    as_json = "--json" in args
    words = [a for a in args if not a.startswith("--")]
    routes, _ = read(path)
    found = [r for r in routes if matches(r, words)]
    name = (path or default_file()).name
    if as_json:
        print(json.dumps(found, indent=2, ensure_ascii=False))
        return 0
    for r in found:
        cites = f"  [{', '.join(r['cites'])}]" if r["cites"] else ""
        print(f"{r['number']:3d}  {r['title'] or '(no title)'}  ({name}:{r['line']}){cites}")
        if words:
            print(f"     {r['text']}\n")
    if words:
        print(f"closed: {len(found)} of {len(routes)} closed routes hold all of: {' '.join(words)}")
    else:
        print(f"closed: {len(routes)} closed routes in {name}")
    return 0
