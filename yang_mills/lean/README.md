# YangMills (Lean 4 project)

Author: Mutungisa Edgar

Lean 4 formalisation work for the Yang-Mills existence and mass gap programme.

## Pinned versions

- Lean toolchain: see `lean-toolchain` (currently `leanprover/lean4:v4.37.0-rc2`)
- Mathlib and its dependencies: exact commits pinned in `lake-manifest.json`

## Build

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
cd yang_mills/lean
lake exe cache get   # download precompiled Mathlib
lake build
```

A clean build ends with `Build completed successfully`. Every main theorem is followed by
`#print axioms`; an acceptable result lists only `propext`, `Classical.choice` and `Quot.sound`.

## Contents

| File | What it contains |
|---|---|
| `YangMills/Basic.lean` | Setup test theorems |
| `YangMills/Lattice.lean` | Periodic lattice, gauge fields, plaquettes, gauge transformations, Wilson action; gauge invariance |
| `YangMills/SUN.lean` | SU(N), the normalised real trace, the SU(N) Wilson action and its basic properties |
| `YangMills/Compact.lean` | SU(N) is a compact topological group (missing from Mathlib) |
| `YangMills/Measure.lean` | Haar measure on SU(N), the lattice Yang-Mills measure, proof that it is a probability measure |
| `YangMills/Haar.lean` | Haar measure on a compact group is right-invariant and inversion-invariant |
| `YangMills/Gauge.lean` | Gauge invariance of the Yang-Mills measure; Elitzur's theorem for one link |
| `YangMills/ProductDensity.lean` | Product densities on finite products of probability spaces |
| `YangMills/TwoD.lean` | Exact 2D solution with free boundary: independent plaquettes, abelian Stokes theorem, exact Wilson loop, area law |
| `YangMills/U1.lean` | The area law for 2D U(1) lattice gauge theory with free boundary |
| `YangMills/Commutant.lean` | A matrix commuting with all of SU(N) is a scalar multiple of the identity |
| `YangMills/Mean.lean` | A conjugation-invariant law on SU(N) has mean matrix `(E[tr U]/N)·1`; applied to the one-plaquette law |
| `YangMills/Update.lean` | Resampling one coordinate of a product measure preserves it |
| `YangMills/Word.lean` | Integrating independent SU(N) variables out of the trace of a word, each variable used once |
| `YangMills/Joint.lean` | Joint law of horizontal links, first vertical links and plaquettes in 2D |
| `YangMills/Loop.lean` | Group algebra: the Wilson loop on a rectangle as a word in the plaquettes |
| `YangMills/Curry.lean` | Flat and nested finite products of a probability measure agree |
| `YangMills/NonAbelian2D.lean` | Exact SU(N) Wilson loop in 2D with free boundary: `E[tr W] = N·w^(T·L)` |
| `YangMills/AreaLawSU.lean` | |w| < 1 for SU(N), N ≥ 2: the 2D SU(N) area law |
| `YangMills/SubLoop.lean` | Exact Wilson loop and area law for any rectangle inside the lattice |
| `YangMills/StrongCoupling.lean` | Dimension-free strong-coupling expansion: one-link vanishing, subset sums, counting |
| `YangMills/StrongCouplingTorus.lean` | Wilson-loop bound on the d-dimensional periodic lattice; the 4D case |
| `YangMills/Twist.lean` | Centre twists preserve Haar measure; twist vanishing; independence of disjoint link sets |
| `YangMills/Cluster.lean` | Cluster of a Wilson loop; factorisation of expansion terms; cluster twist vanishing |
| `YangMills/Animals.lean` | Counting polymers that grow from a set of links, uniformly in the volume (Kotecký–Preiss-type induction) |
| `YangMills/AreaLawAbstract.lean` | Area-law bound on any lattice from a cut condition |
| `YangMills/AreaLaw4D.lean` | Rectangular Wilson loops on (ℤ/L)^(d+2): centre cut, column counting, **area law in 4D** |
| `YangMills/Audit.lean` | `#print axioms` for every main theorem |

Plain-English review of every definition and theorem: `../notes/formalisation_2_5.md` and
`../notes/plan_2_6.md` `../notes/nonabelian_2d.md` and `../notes/strong_coupling_4d.md`.
