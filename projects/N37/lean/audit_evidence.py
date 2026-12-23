#!/usr/bin/env python3
"""Fail unless every requested theorem has only allowed transitive axioms."""
import re
import sys
from pathlib import Path

audit = Path(sys.argv[1]).read_text()
expected = set(re.findall(r"^#print axioms (\S+)", Path("AxiomAudit.lean").read_text(), re.M))
results = {}
for row in audit.splitlines():
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", row)
    if match:
        theorem, axioms = match.groups()
        results[theorem] = {a.strip() for a in axioms.split(",") if a.strip()}
    else:
        match = re.fullmatch(r"'([^']+)' does not depend on any axioms", row)
        if match:
            results[match[1]] = set()
assert expected == set(results), (expected - set(results), set(results) - expected)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem, axioms in results.items():
    assert axioms <= allowed, (theorem, axioms - allowed)
assert "N37.q24_unconditional" in results

paths = sorted(Path("N37").glob("*.lean")) + [Path("N37.lean"), Path("AxiomAudit.lean")]
for path in paths:
    src = path.read_text()
    banned = r"(?m)\b(?:sorry|admit|native_decide|sorryAx)\b|^\s*(?:private\s+)?axiom\b"
    match = re.search(banned, src)
    assert not match, (str(path), match.group() if match else "")
print(f"Transitive axiom audit passed: {len(results)} declarations.")
print(f"Allowed dependency union: {', '.join(sorted(set.union(set(), *results.values())))}.")
print(f"Forbidden-placeholder scan passed: {len(paths)} Lean files.")

