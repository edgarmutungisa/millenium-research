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
- What does Novickis (Zenodo 2026, Lean proof for U(1) strong coupling) actually prove? Still
  unread: zenodo.org is not on this environment's allowed hosts, and adding it needs your approval.
  Our 2D results do not depend on it.
- PARTLY ANSWERED 2026-12-09: in Shen–Zhu–Zhu (2022) "mass gap" (Corollary 1.6) means exponential
  decay of covariances of smooth cylinder functions with disjoint supports, in the unique
  infinite-volume measure. It relies on Riemannian geometry, Langevin SDEs and Bakry–Émery, none in
  Mathlib. Still open: does it give a transfer-matrix spectral gap?
- What is the original journal reference for Migdal (1975)?
- ANSWERED 2026-12-09: Mathlib has SU(N) as a group and general Haar measure, but not compactness of
  SU(N); we proved it ourselves (`YangMills/Compact.lean`).
- ANSWERED 2026-12-09: right invariance of Haar on compact groups and gauge invariance of the
  lattice measure are now proved in Lean (`Haar.lean`, `Gauge.lean`).
- Has the Dobrushin uniqueness method been applied to lattice Yang-Mills in the literature?
  Shen–Zhu–Zhu (2022, p. 6) say it has not been "carried out in detail". If true, a careful
  version could be a genuine (small) contribution. Needs a literature check first.
- PARTLY ANSWERED 2026-12-10: Schur orthogonality turned out not to be needed for the fundamental
  representation; the commutant argument suffices (`Mean.lean`). Still open for other
  representations.
- ANSWERED 2026-12-10: |E_ν[tr U]| < N for SU(N), N ≥ 2, every β, proved in `AreaLawSU.lean`.
  The proof needed only full support of the plaquette law and one non-central diagonal matrix.
- How does the exact 2D formula change on the torus, where the plaquettes are not independent?
  (KNOWN in the physics literature through character expansions; not formalised.)
- Elitzur at L = 1: does E[U_e] = 0 still hold on a one-site torus for β ≠ 0? Our proof needs L ≥ 2.

- IDEA to check: the small negative plaquette correlation (≈ −3 × 10⁻⁵) on the 2D torus comes from
  the global constraint Σθ_p = 2πQ. Can we derive its exact size?
- Simulation error bars at large β: run a proper autocorrelation analysis (integrated
  autocorrelation time) before using any simulation number in a paper.
- Where exactly does 4D SU(2) leave the strong-coupling regime, and how does that compare with the
  coupling range |β| < 1/48 of Shen–Zhu–Zhu (2022) in d = 4 (their β uses 't Hooft scaling)?

- Stage B is done for planar rectangles (2026-12-10). Open: general loops (minimal spanning
  surface); a larger β-range (better constants in `growSum_le`); a systematic search for earlier
  formalisations of lattice gauge area laws, before any claim to be first.
- Prior work found 2026-12-10: the Lean project `lgt` (strong-coupling mass gap for U(n), any
  d ≥ 2, Dobrushin method, no area law) and arXiv 2611.38488 (read 2026-12-10: Lean-checked 3D area law at every coupling
  for U(1) and groups containing the scalars; not SU(N), not 4D). What should our next stage be, given that Stage C is already formalised
  elsewhere?
- ANSWERED 2026-12-10: is `rectWord` really the loop around the rectangle? Yes, proved in
  `RectPath.lean` (`rect_isClosedPath`).
- Paper split: two papers (2D exact; strong-coupling area law) or three (adding foundations)?
- Stage C: the normalised two-point function is a ratio. Do we need the full logarithm-of-Z
  cluster expansion, or does a direct "connected polymer joins both observables" argument suffice
  for exponential decay?
- Stage C (4D mass gap at strong coupling): Kotecký–Preiss criterion or Dobrushin uniqueness?
  Which is shorter to formalise? Shen–Zhu–Zhu (2022) say the Dobrushin route has not been carried
  out in detail for lattice Yang–Mills.

## P versus NP

## Tools and method

- The Lean toolchain is a release candidate (`v4.37.0-rc2`) because Mathlib's main branch pins it.
  Should we stay on Mathlib's main branch or pin a stable tagged release before formal work begins?
