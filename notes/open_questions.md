# Open Questions

Author: Mutungisa Edgar

Things we do not yet understand, newest first. Move an item to the progress log once it is answered.

## Yang-Mills

- ANSWERED 2026-12-09 (see problem_statement.md): the axioms of [45] or [35] or stronger; mass
  gap means spec H ⊂ {0} ∪ [Δ, ∞) with Δ > 0 and m < ∞.
- What exactly does "non-trivial" mean in the Clay statement? It is not defined separately; our
  reading is that the asymptotic-freedom condition forces it. Is that the standard reading?
- Why is reflection positivity so central? It is how a Euclidean (probabilistic) theory gives
  back a Hilbert space and a positive Hamiltonian. We need to work through a simple example.
- PARTLY ANSWERED 2026-12-09: Osterwalder–Seiler (1978) prove reflection positivity and, at strong
  coupling, exponential clustering. Still to do: read the paper itself for the exact theorem
  (groups, dimension, constants).
- PARTLY ANSWERED 2026-12-09: Balaban's bounds are uniform in the lattice spacing on a finite 4D
  torus; missing are observables, infinite volume and a volume-uniform gap (per Clay). We have not
  read Balaban.
- ANSWERED 2026-12-09: Wilson's action is in Phys. Rev. D 10 (1974) 2445–2459 (Crossref
  confirmed); Clay cites the 1975 Erice lectures instead.
- What does Novickis (Zenodo 2026, Lean proof for U(1) strong coupling) actually prove? Read
  before Prompt 2.6.
- In Shen–Zhu–Zhu (2022), how is "mass gap" defined: decay of correlations for which observables,
  and does it give a transfer-matrix spectral gap? Which steps rely on Mathlib content that may not
  exist (Riemannian geometry on SU(N), Langevin SDEs)?
- What is the original journal reference for Migdal (1975)?
- Does Mathlib have the special unitary group SU(N) and Haar measure on compact groups in a form
  we can use? (Prompt 2.5)

## P versus NP

## Tools and method

- The Lean toolchain is a release candidate (`v4.37.0-rc2`) because Mathlib's main branch pins it.
  Should we stay on Mathlib's main branch or pin a stable tagged release before formal work begins?
