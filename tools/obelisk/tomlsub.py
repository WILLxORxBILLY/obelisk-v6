"""A reader for the small part of TOML this repository uses (Python 3.9 has no tomllib).

Read: comments, `[table]`, `[a.b]`, `[[array of tables]]`, and `key = value` where the value is a
basic or literal string, an integer, `true`/`false`, or an array of those (on one line or over
several). Not read: dates, floats, inline tables, multi-line strings, dotted keys. Anything not
read raises ValueError with the line number, so a file is never half understood.

  python3 -m tools.obelisk.tomlsub     run the self-tests
"""
import re

_KEY = re.compile(r'^\s*([A-Za-z0-9_-]+|"[^"]*")\s*=\s*(.*)$')
_ESC = {"n": "\n", "t": "\t", '"': '"', "\\": "\\"}


def _scan(text, i, ln):
    """One value starting at text[i]; returns (value, index after it)."""
    c = text[i]
    if c == '"':
        out, j = [], i + 1
        while j < len(text) and text[j] != '"':
            if text[j] == "\\":
                j += 1
                if j >= len(text) or text[j] not in _ESC:
                    raise ValueError(f"line {ln}: string escape not read")
                out.append(_ESC[text[j]])
            else:
                out.append(text[j])
            j += 1
        if j >= len(text):
            raise ValueError(f"line {ln}: string not closed")
        return "".join(out), j + 1
    if c == "'":
        j = text.find("'", i + 1)
        if j < 0:
            raise ValueError(f"line {ln}: string not closed")
        return text[i + 1:j], j + 1
    if c == "[":
        items, j = [], i + 1
        while True:
            j = _skip(text, j)
            if j >= len(text):
                raise ValueError(f"line {ln}: array not closed")
            if text[j] == "]":
                return items, j + 1
            v, j = _scan(text, j, ln)
            items.append(v)
            j = _skip(text, j)
            if j < len(text) and text[j] == ",":
                j += 1
            elif j >= len(text) or text[j] != "]":
                raise ValueError(f"line {ln}: array item not followed by , or ]")
    m = re.match(r"(true|false|[+-]?\d+)(?![\w.:-])", text[i:])
    if not m:
        raise ValueError(f"line {ln}: value not read: {text[i:].splitlines()[0]!r}")
    tok = m.group(1)
    return (tok == "true") if tok in ("true", "false") else int(tok), i + len(tok)


def _skip(text, j):
    """Past spaces, line ends and comments."""
    while j < len(text):
        if text[j] in " \t\r\n":
            j += 1
        elif text[j] == "#":
            k = text.find("\n", j)
            j = len(text) if k < 0 else k
        else:
            break
    return j


def _open_brackets(s):
    """Bracket depth of s outside strings and comments (0 = every array is closed)."""
    depth, i = 0, 0
    while i < len(s):
        c = s[i]
        if c in "\"'":
            j = i + 1
            while j < len(s) and s[j] != c:
                j += 2 if (c == '"' and s[j] == "\\") else 1
            i = j
        elif c == "#":
            j = s.find("\n", i)
            i = len(s) if j < 0 else j
            continue
        elif c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
        i += 1
    return depth


def loads(text):
    root = {}
    cur = root
    lines = text.splitlines()
    n = 0
    while n < len(lines):
        ln, line = n + 1, lines[n].strip()
        n += 1
        if not line or line.startswith("#"):
            continue
        m = re.match(r"^\[\[([A-Za-z0-9_.-]+)\]\]\s*(#.*)?$", line)
        if m:
            parts, t = m.group(1).split("."), root
            for p in parts[:-1]:
                t = t.setdefault(p, {})
                if isinstance(t, list):
                    t = t[-1]
            cur = {}
            t.setdefault(parts[-1], []).append(cur)
            continue
        m = re.match(r"^\[([A-Za-z0-9_.-]+)\]\s*(#.*)?$", line)
        if m:
            cur = root
            for p in m.group(1).split("."):
                cur = cur.setdefault(p, {})
                if isinstance(cur, list):
                    cur = cur[-1]
            continue
        m = _KEY.match(line)
        if not m:
            raise ValueError(f"line {ln}: not read: {line!r}")
        key, rest = m.group(1).strip('"'), m.group(2)
        while _open_brackets(rest) > 0 and n < len(lines):
            rest += "\n" + lines[n]
            n += 1
        value, j = _scan(rest, 0, ln)
        if _skip(rest, j) < len(rest):
            raise ValueError(f"line {ln}: text after the value: {rest[j:]!r}")
        if key in cur:
            raise ValueError(f"line {ln}: key {key!r} given twice")
        cur[key] = value
    return root


def load(path):
    with open(path, encoding="utf-8") as f:
        return loads(f.read())


def _selftest():
    doc = loads('''
# a comment
name = "obelisk_v6"   # trailing comment
targets = ["A", "B",
           'C']       # over two lines
n = -3
[leanOptions]
autoImplicit = false
relaxed = true
[[require]]
name = "physlib"
rev = "22985c#d"
[[require]]
name = "checkdecls"
[a.b]
path = 'x\\y'
esc = "q\\"r"
''')
    assert doc["name"] == "obelisk_v6"
    assert doc["targets"] == ["A", "B", "C"]
    assert doc["n"] == -3
    assert doc["leanOptions"] == {"autoImplicit": False, "relaxed": True}
    assert [r["name"] for r in doc["require"]] == ["physlib", "checkdecls"]
    assert doc["require"][0]["rev"] == "22985c#d"
    assert doc["a"]["b"] == {"path": "x\\y", "esc": 'q"r'}
    assert loads("") == {}
    for bad in ["x = 1.5", "x = {a = 1}", "x = 1\nx = 2", 'x = "open', "just words", "x = [1, 2"]:
        try:
            loads(bad)
        except ValueError:
            continue
        raise AssertionError(f"should not be read: {bad!r}")
    print("tomlsub: 9 reads and 6 refusals OK")


if __name__ == "__main__":
    _selftest()
