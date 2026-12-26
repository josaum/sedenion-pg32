#!/usr/bin/env python3
"""Rebuild every module in a clean directory and audit all public declarations."""
from pathlib import Path
from tempfile import TemporaryDirectory
import collections, os, re, shutil, subprocess, sys

ROOT = Path(__file__).resolve().parent
PKG = "SedenionPG32"
LEAN = os.environ.get("LEAN", "lean")
sources = {p.stem: p for p in sorted((ROOT / PKG).glob("*.lean"))}
order, visiting = [], set()
checks = {}
for name, path in sources.items():
    ns = []
    code = path.read_text(encoding="utf-8")
    if re.search(r'\b(axiom|axioms|sorry|admit|unsafe|native_decide|run_tac|run_cmd|noncomputable|opaque|partial|extern|implemented_by)\b|set_option\s+debug\.skipKernelTC', code):
        raise RuntimeError(f"Unexpected source construct in {path.name}")
    for line in code.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("section "):
            ns.append("")
        elif line.startswith("end "):
            scope = ns.pop()
            assert not scope or scope == line.split()[1]
        else:
            m = re.match(r'^(?:local )?(theorem|def|abbrev|inductive|structure|class|instance)\s+(?:\(priority := high\)\s+)?([^\s:]+)',line)
            if m:
                kind, symbol = m.groups()
                key = ".".join(s for s in ns + [symbol] if s)
                if key in checks: raise RuntimeError("Duplicate " + key)
                checks[key] = kind
    assert not ns

def visit(name):
    if name in order: return
    if name in visiting: raise RuntimeError("Cyclic dependency")
    visiting.add(name)
    for dep in re.findall(r"^import\s+(\S+)",sources[name].read_text(encoding="utf-8"), re.M):
        if not dep.startswith(PKG + "."): raise RuntimeError("External module " + dep)
        visit(dep.split(".")[1])
    visiting.remove(name)
    order.append(name)

visit("AdaptiveResults")
if set(order) != set(sources):
    raise RuntimeError(f"Unreachable modules {set(sources) - set(order)}")
audit = "import SedenionPG32.AdaptiveResults\n\n" + "".join(f"#print axioms {n}\n" for n in checks)
if (ROOT / "Audit.lean").read_text(encoding="utf-8") != audit:
    raise RuntimeError("Audit.lean does not list precisely the expected declarations")
env = os.environ.copy()
env["LEAN_PATH"] = "."
env.pop("LEAN_SRC_PATH",None)
with TemporaryDirectory(prefix="cd-lean-") as temp:
    work = Path(temp)
    (work/PKG).mkdir()
    for p in sources.values(): shutil.copyfile(p,work/PKG/p.name)
    shutil.copyfile(ROOT/"Audit.lean",work/"Audit.lean")
    def run(*args):
        result = subprocess.run([LEAN,*args], env=env, cwd=work,
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                text=True,encoding="utf-8")
        if result.returncode != 0 or "warning:" in result.stdout:
            print(result.stdout,flush=True)
            raise RuntimeError(f"Lean failed or emitted a warning for {args[-1]} ({result.returncode})")
        return result.stdout
    version=run("--version").strip()
    if "version 4.34.1," not in version:
        raise RuntimeError("Use Lean 4.34.1")
    print(version,flush=True)
    for name in order:
        rel = f"{PKG}/{name}"
        run("-j1","-o",rel+".olean",rel+".lean")
        print("OK", name,flush=True)
    result = run("-j1","Audit.lean")
    print(result,end="")
    observed = re.findall(r"^'(.+)' does not depend on any axioms$",result,re.M)
    if set(observed) != set(checks) or len(observed) != len(checks) or "depends on axioms:" in result:
        raise RuntimeError("Missing or impure declarations: " + str(sorted(set(checks) - set(observed))))
    print("Verified",len(order),"modules,",len(checks),"declarations,",list(checks.values()).count("theorem"),"theorems, 0 axiom dependencies.")
    print("Inventory",dict(sorted(collections.Counter(checks.values()).items())))
