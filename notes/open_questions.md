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
- ANSWERED 2026-12-09: Mathlib has SU(N) as a group and general Haar measure, but not compactness of
  SU(N); we proved it ourselves (`YangMills/Compact.lean`).
- To prove in Lean: right invariance of Haar measure on SU(N) (compact groups are unimodular), and
  then gauge invariance of the lattice Yang-Mills measure.

- IDEA to check: the small negative plaquette correlation (≈ −3 × 10⁻⁵) on the 2D torus comes from
  the global constraint Σθ_p = 2πQ. Can we derive its exact size?
- Simulation error bars at large β: run a proper autocorrelation analysis (integrated
  autocorrelation time) before using any simulation number in a paper.
- Where exactly does 4D SU(2) leave the strong-coupling regime, and how does that compare with the
  coupling range |β| < 1/48 of Shen–Zhu–Zhu (2022) in d = 4 (their β uses 't Hooft scaling)?

## P versus NP

## Tools and method

- The Lean toolchain is a release candidate (`v4.37.0-rc2`) because Mathlib's main branch pins it.
  Should we stay on Mathlib's main branch or pin a stable tagged release before formal work begins?
