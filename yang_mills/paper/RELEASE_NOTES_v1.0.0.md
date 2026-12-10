Author: Mutungisa Edgar, Kabale University, Uganda

First public release of the Lean 4 + Mathlib formalisation and the accompanying paper
"Machine-checked Wilson loop theorems for SU(N) lattice gauge theory: the exact area law in two
dimensions and strong-coupling area laws in four dimensions".

What is proved in Lean (no sorry, no admit, no new axioms; 82 theorems audited with
`#print axioms`, each using only propext, Classical.choice and Quot.sound):
- 2D, SU(N), free boundary: E tr W = N w^(ab) for every rectangle, and |w| < 1 for N ≥ 2.
- Any dimension D ≥ 2, SU(N), N ≥ 2, periodic lattice: a perimeter bound, and an area law
  |E tr W| ≤ N K^(2(a+b)) (q/w)^(a·min(b, L−b)) for rectangular loops, with q = 1 − e^(−2|β|).
- D = 4: |E tr W| ≤ N (9/4)^(a+b) (49q)^(a·min(b, L−b)) when 49q ≤ 1.
- The rectangle word is a closed lattice path.

Scope: every mathematical statement here was known before (Gross–Witten 1980,
Osterwalder–Seiler 1978). The contribution is the machine-checked proofs. Nothing here concerns
the continuum limit or the Clay Millennium problem.

Check: install elan, then in yang_mills/lean run `lake exe cache get`, `lake build`, and from the
repository root `./tools/check_proofs.sh`.

Files: wilson_loops.pdf (paper), wilson_loops_arxiv_source.tar.gz (LaTeX source),
yang_mills_lean.zip (Lean sources, scripts and CI workflow).
