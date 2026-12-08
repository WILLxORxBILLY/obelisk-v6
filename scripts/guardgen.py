#!/usr/bin/env python3
"""Append guard entries for whole modules to a Guardrails file, from Lean's own output.

  python3 scripts/guardgen.py Guardrails/Obelisk.lean Obelisk.Readings.Foo Obelisk.Bar ...

For each module: `#print` every `def`/`abbrev`, and `#print axioms` + `#check` every
`theorem`/`lemma`, with names resolved through the module's `namespace` blocks. `private`
declarations are skipped. The module's import is added to the Guardrails file if missing, and
one section per module is appended at the end. Existing entries are never touched, so the
command can be run for one module without regenerating the rest. Needs a built tree
(`lake build <modules>` first).
"""
import json, pathlib, re, subprocess, sys

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?((?:private|protected|noncomputable|partial)\s+)*"
                  r"(theorem|lemma|def|abbrev)\s+([^\s(:{\[]+)")

def decls(path):
    ns, out, depth = [], [], 0
    for line in pathlib.Path(path).read_text().splitlines():
        s = line.strip()
        if s.startswith("/-"): depth += s.count("/-") - s.count("-/"); continue
        if depth > 0:
            depth += s.count("/-") - s.count("-/"); continue
        m = re.match(r"^namespace\s+(\S+)", line)
        if m: ns.append(m.group(1)); continue
        m = re.match(r"^end\s+(\S+)\s*$", line)
        if m and ns and ns[-1] == m.group(1): ns.pop(); continue
        m = DECL.match(line)
        if m and not (m.group(1) or "").strip().startswith("private"):
            kind, name = m.group(2), m.group(3)
            full = ".".join(ns + [name]) if not name.startswith("_root_.") else name[7:]
            out.append((kind, full))
    return out

def main():
    gfile, mods = pathlib.Path(sys.argv[1]), sys.argv[2:]
    text = gfile.read_text()
    cmds = []
    for mod in mods:
        src = mod.replace(".", "/") + ".lean"
        for kind, full in decls(src):
            if kind in ("def", "abbrev"):
                cmd = f"#print {full}"
                if f"\n{cmd}\n" not in text:
                    cmds.append((mod, cmd))
            else:
                for cmd in (f"#print axioms {full}", f"#check {full}"):
                    if f"\n{cmd}\n" not in text:
                        cmds.append((mod, cmd))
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
