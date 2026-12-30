# Reading the checks

Version 1.00. Scope of the formal statements and their kernel dependencies.

The [claim map](CLAIM_MAP.tsv) identifies the two comparison targets and supporting results. PROVED marks the Lean implication with its mathematical assumptions. PROVED GIVEN identifies a result used from a companion paper. [The guide](WHAT_TO_READ.md) specifies the inputs. None of the claims depends on a numerical check performed for this paper.

The [audit](AUDIT.md) reports which foundational axioms occur in the proofs. The permitted three are propositional extensionality, classical choice and soundness of quotient equality. Hypotheses are visible in theorem types, so they do not appear in the axiom lists. In particular the main theorem has five arguments from other works even though its axiom list is the same as that of the difference lemma.

The script `scripts/check.sh` checks the hashes of the sources, scans for unfinished proofs, builds the solution and runs the [axiom probe](PrintAxioms.lean) and audit. To regenerate the audit table, run `python3 -B scripts/audit.py --markdown` from this directory. The comparison file reproduces the definitions and leaves the two target proofs open. Comparator checks that the solution establishes those statements. The paranoid comparison adds other proof checkers. Human comparison with the source text is a separate question.
