#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Verify the pinned sources, build the proof and compare the recorded kernel dependencies.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
    exec python3 -B scripts/audit.py --test
fi
sha256sum --check FROZEN_STATEMENTS_SHA256SUMS
python3 -B scripts/audit.py --scan
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake --no-cache build
python3 -B scripts/audit.py
lake env lean PrintAxioms.lean
printf '%s\n' 'Source and proof checks passed.'
