# TwinFactorization (Lean 4 + Mathlib)

Machine-checked proofs of Theorems 3.2-3.4, Theorem 3.7(c), Lemma 4.1 + Theorem 4.2 (one class), and
Theorem 5.4 for p = 3 (conditional on two primes in (m/2, m]) for the divisor graph of the Revision 3 draft.
See the header of `TwinFactorization/Basic.lean` for what is and is not formalized.

To check it yourself (optional):
1. Install VS Code and the "Lean 4" extension (it installs `elan`).
2. In a terminal in this folder:  `lake exe cache get`  then  `lake build`
3. A clean build with no errors means every theorem was verified. The `#print axioms` lines
   at the end list only propext, Classical.choice and Quot.sound (no `sorryAx`).
