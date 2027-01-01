"""Fail unless each audited theorem has exactly one Lean report with allowed axioms."""
from pathlib import Path
import re
import sys

checks = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text().strip(), re.M)
assertions = Path(sys.argv[1]).read_text(encoding="utf-8").strip().splitlines()
if not checks or len(checks) != len(set(checks)) or len(assertions) != len(checks):
    raise SystemExit("Missing or duplicate axiom reports")
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = set()
for name, row in zip(checks, assertions):
    if row == f"'{name}' does not depend on any axioms":
        continue
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row)
    if m is None or m[1] != name:
        raise SystemExit(f"Unexpected output for {name}: {row}")
    used.update(m[2].split(", "))
if used - allowed:
    raise SystemExit("Disallowed axioms " + str(used - allowed))
print(len(checks), "theorems audited. Axioms used:", ", ".join(sorted(used)))
