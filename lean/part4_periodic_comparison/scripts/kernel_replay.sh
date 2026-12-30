#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Repeat the module check and the comparison with the standalone statement file.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
    exec python3 -B scripts/audit.py --test
fi
sha256sum --check FROZEN_STATEMENTS_SHA256SUMS
lake --no-cache build Periodic RegistrySolution
LEAN_NUM_THREADS=1 lake env leanchecker Periodic
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator
