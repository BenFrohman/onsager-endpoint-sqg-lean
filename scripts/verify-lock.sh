#!/usr/bin/env bash
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
# Truth Gate driver: static lock checks (scripts/verify-lock.py), lake build of the package and of the semantics
# library, and the axiom audit of every public locked theorem and correspondence.
# Usage: scripts/verify-lock.sh [--require-approval]. Never edit the lock or Semantics to make this pass.
set -uo pipefail
cd "$(dirname "$0")/.."
reject() { echo "TRUTH GATE: REJECT $1"; exit 1; }
stage() { echo "== $1"; }
stage "static checks"
python3 scripts/verify-lock.py "$@" || exit 1
stage "lake build (Mathlib from cache)"
lake exe cache get || reject mathlib-cache-failed
lake build 2>&1 | tee /tmp/tg_lake_build.log || reject lake-build-failed
lake build TruthGate 2>&1 | tee -a /tmp/tg_lake_build.log || reject truthgate-build-failed
if grep -Eq "declaration uses 'sorry'|^error" /tmp/tg_lake_build.log; then reject lake-build-reported-error-or-sorry; fi
stage "axiom audit of every locked theorem and correspondence"
lake env lean scripts/TruthGateAudit.lean > /tmp/tg_axioms.txt 2>&1 || { cat /tmp/tg_axioms.txt; reject axiom-audit-failed; }
python3 - /tmp/tg_axioms.txt truth-gate.lock.json <<'PY' || reject nonstandard-axioms
import json, re, sys
text = open(sys.argv[1], encoding="utf-8").read()
lock = json.load(open(sys.argv[2], encoding="utf-8"))
ok = re.compile(r"depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*)?\]$|does not depend on any axioms$")
lines = []
for l in text.splitlines():
    if lines and l[:1].isspace(): lines[-1] += " " + l.strip()
    else: lines.append(l)
lines = [l for l in lines if l.strip()]
bad = [l for l in lines if not ok.search(l)]
ns = lock["truthNamespace"]
names = {e["publicTheorem"] for e in lock["entries"]} | {ns + ".intended_correspondence_" + e["id"] for e in lock["entries"]}
seen = {m.group(1) for l in lines for m in [re.match(r"'([^']+)' ", l)] if m}
print(f"axiom audit: {len(lines)} reports, {len(bad)} not a standard-axiom report")
for b in bad: print("BAD:", b)
if "sorryAx" in text: print("sorryAx present"); sys.exit(1)
if names - seen: print("missing reports for:", sorted(names - seen)); sys.exit(1)
sys.exit(1 if bad else 0)
PY
echo "TRUTH GATE PASS at $(git rev-parse HEAD) toolchain $(cat lean-toolchain)"
