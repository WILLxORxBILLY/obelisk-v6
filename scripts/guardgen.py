#!/usr/bin/env python3
"""Append guard entries for whole modules to a Guardrails file, from Lean's own output.

  python3 scripts/guardgen.py Guardrails/Obelisk.lean Obelisk.Readings.Foo Obelisk.Bar ...

For each module: `#print` every `def`/`abbrev`/`structure`/`inductive`/`class`, and
`#print axioms` + `#check` every `theorem`/`lemma`, with names resolved through the module's
`namespace` blocks. `private` declarations are skipped. A definition that already has a
`#print equations` entry is left alone. The module's import is added to the Guardrails file if
missing, and one section per module is appended at the end. Existing entries are never touched,
so the command can be run for one module without regenerating the rest. Needs a built tree
(`lake build <modules>` first).

`scripts/layers.py` reads declarations with the same `decls` and fails the check when one has no
entry, so the generator and the check cannot disagree about what a declaration is.
"""
import json, pathlib, re, subprocess, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from audit import strip  # drops comments and string contents

MODS = r"(?:private|protected|noncomputable|partial)"
KINDS = r"theorem|lemma|def|abbrev|structure|inductive|class"
DECL = re.compile(rf"^(?:@\[[^\]]*\]\s*)*((?:{MODS}\s+)*)({KINDS})\s+([^\s(:{{\[]+)")
# A line that starts a declaration of one of KINDS in any layout. One that DECL does not read
# (an indented `theorem`, say) is reported, so no declaration is skipped silently.
LOOSE = re.compile(rf"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:{MODS}|unsafe|scoped|local)\s+)*(?:{KINDS})\b")
PROVED = ("theorem", "lemma")

def decls(path):
    """(found, unread). found: the public declarations of one file as (kind, full name).
    unread: (line number, text) of each line that starts a declaration in a form not read here.
    Not read at all: `instance`, `example`, and anything a macro or `deriving` generates."""
    ns, found, unread = [], [], []
    for ln, line in enumerate(strip(pathlib.Path(path).read_text()).splitlines(), 1):
        m = re.match(r"^namespace\s+(\S+)", line)
        if m: ns.append(m.group(1)); continue
        m = re.match(r"^end\s+(\S+)\s*$", line)
        if m and ns and ns[-1] == m.group(1): ns.pop(); continue
        m = DECL.match(line)
        if not m:
            if LOOSE.match(line): unread.append((ln, line.strip()))
            continue
        if "private" in m.group(1).split():
            continue
        kind, name = m.group(2), m.group(3)
        full = ".".join(ns + [name]) if not name.startswith("_root_.") else name[7:]
        found.append((kind, full))
    return found, unread

def missing(kind, full, text):
    """The guard commands for one declaration that `text` (a Guardrails file) does not hold."""
    held = lambda cmd: f"#guard_msgs in\n{cmd}\n" in text
    if kind in PROVED:
        cmds = [f"#print axioms {full}", f"#check {full}"]
    elif held(f"#print equations {full}"):
        cmds = []
    else:
        cmds = [f"#print {full}"]
    return [c for c in cmds if not held(c)]

def main():
    gfile, mods = pathlib.Path(sys.argv[1]), sys.argv[2:]
    text = gfile.read_text()
    cmds = []
    for mod in mods:
        src = mod.replace(".", "/") + ".lean"
        found, unread = decls(src)
        for ln, line in unread:
            sys.exit(f"{src}:{ln}: a declaration in a form guardgen does not read: {line}")
        for kind, full in found:
            cmds += [(mod, cmd) for cmd in missing(kind, full, text)]
    if not cmds:
        print(f"{gfile}: 0 new entries for {len(mods)} modules (all already guarded)")
        return
    probe = "\n".join(f"import {m}" for m in mods)
    probe += "\nset_option pp.funBinderTypes true\nset_option pp.coercions.types true\n"
    first = probe.count("\n") + 1
    probe += "\n".join(c for _, c in cmds) + "\n"
    tmp = pathlib.Path("/tmp/guardgen_probe.lean"); tmp.write_text(probe)
    r = subprocess.run(["lake", "env", "lean", "--json", str(tmp)], capture_output=True, text=True)
    by_line = {}
    for line in r.stdout.splitlines():
        if not line.startswith("{"): continue
        m = json.loads(line)
        if m["severity"] == "error":
            sys.exit(f"ERROR line {m['pos']['line']}: {m['data']}")
        if "module system" in m["data"]: continue
        by_line.setdefault(m["pos"]["line"], []).append(m["data"])
    imports = [l for l in text.splitlines() if l.startswith("import ")]
    new_imports = [f"import {m}" for m in mods if f"import {m}" not in imports]
    if new_imports:
        idx = text.find(imports[-1]) + len(imports[-1])
        text = text[:idx] + "\n" + "\n".join(new_imports) + text[idx:]
    out, cur = [], None
    for k, (mod, cmd) in enumerate(cmds):
        if mod != cur:
            cur = mod
            out += ["", f"/-! ## {mod} — `{mod.replace('.', '/')}.lean` -/"]
        got = by_line.get(first + k)
        if not got or len(got) != 1:
            sys.exit(f"BAD {cmd}: {got}")
        out += ["", "/--", "info: " + got[0].rstrip("\n"), "-/", "#guard_msgs in", cmd]
    gfile.write_text(text.rstrip("\n") + "\n" + "\n".join(out) + "\n")
    print(f"{gfile}: {len(cmds)} entries for {len(mods)} modules")

if __name__ == "__main__":
    main()
