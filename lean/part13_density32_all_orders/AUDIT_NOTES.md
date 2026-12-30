# Interpreting the audit

Version 1.00 · 28 December 2026 · Dave Goel

The [claim map](CLAIM_MAP.tsv) identifies five conditional comparison targets.
The remaining declarations document supporting arguments. PROVED refers to a
Lean statement with its displayed hypotheses. PROVED GIVEN names inputs or
earlier implications used in a deduction. CHECKED BY COMPUTER identifies the
external integer searches, recorded in [SEARCHES.md](SEARCHES.md). Numerical
counts and maximizing scores are outside the verified claims.

The [dependency table](AUDIT.md) reports 81 distinct declarations. Kernel
axioms and mathematical assumptions are different. For example, the order
lemma has seven explicit hypothesis arguments in its type, although its
axiom list contains only propositional extensionality, classical choice and
quotient soundness. The [reading guide](WHAT_TO_READ.md) explains all twelve
inputs used across the five results.

The comparison challenge has one open body per target. The solution imports
only the proof library. Run `./scripts/check.sh` to check the source, frozen
inputs, compilation and mapped axiom lists. After building, use
`python3 -B scripts/audit.py --markdown` to regenerate the dependency table.

Copyright (C) Dave Goel 2026–now. All rights reserved.
