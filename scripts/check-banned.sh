#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
# Fails if any Lean source contains a forbidden tactic or axiom keyword, or lacks the
# Apache-2.0 copyright header.
set -euo pipefail
cd "$(dirname "$0")/.."
pat='\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe|partial)[[:space:]]|set_option[[:space:]]+warn\.sorry'
files=$(git ls-files '*.lean')
fail=0
if grep -En "$pat" $files; then
  echo "[FAIL] forbidden keyword found" >&2
  fail=1
fi
for f in $files; do
  if ! head -5 "$f" | grep -q 'Copyright (c) 2026 Benjamin Stanley Frohman'; then
    echo "[FAIL] $f: missing copyright header" >&2; fail=1
  fi
  if ! head -5 "$f" | grep -q 'Apache 2.0'; then
    echo "[FAIL] $f: missing Apache 2.0 license line" >&2; fail=1
  fi
done
[ "$fail" -eq 0 ] || exit 1
echo "[PASS] no sorry / admit / native_decide / sorryAx / axiom declarations in any .lean file ($(echo $files | wc -w) files)"
echo "[PASS] every .lean file carries the Apache-2.0 header 'Copyright (c) 2026 Benjamin Stanley Frohman'"
