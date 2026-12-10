#!/usr/bin/env bash
# Author: Mutungisa Edgar
# Verifies the Yang-Mills Lean development: no sorry/admit/axiom declarations, and every audited
# theorem depends only on Lean's standard axioms (propext, Classical.choice, Quot.sound).
set -euo pipefail
cd "$(dirname "$0")/../yang_mills/lean"

echo "== Searching for sorry, admit and axiom declarations"
if grep -rnwE '^\s*(axiom|sorry|admit)|\bsorry\b|\badmit\b' YangMills/ YangMills.lean \
    | grep -v -- '--' ; then
  echo "FAIL: found sorry, admit or axiom"; exit 1
fi

echo "== Axiom audit"
lake env lean YangMills/Audit.lean > /tmp/audit_out.txt 2>&1 || { cat /tmp/audit_out.txt; exit 1; }
python3 - /tmp/audit_out.txt <<'PY'
import re, sys
text = open(sys.argv[1]).read()
ok = {"propext", "Classical.choice", "Quot.sound"}
found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S)
none = re.findall(r"'([^']+)' does not depend on any axioms", text)
bad = [(n, a) for n, a in found if not {x.strip() for x in a.split(",")} <= ok]
if "error" in text.lower() and not found:
    print(text); sys.exit(1)
if bad:
    for n, a in bad: print("FAIL:", n, "uses", " ".join(a.split()))
    sys.exit(1)
print(f"OK: {len(found) + len(none)} audited theorems use only standard axioms")
PY
