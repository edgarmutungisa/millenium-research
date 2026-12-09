# Formalising Lattice Gauge Theory in Lean 4 (Prompt 2.5)

Author: Mutungisa Edgar
Date: 9 December 2026
Lean files: `yang_mills/lean/YangMills/{Lattice, SUN, Compact, Measure, Audit}.lean`
Toolchain: Lean 4 `v4.37.0-rc2`, Mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

**Claim status.** Everything below marked OURS AND VERIFIED compiles in Lean with no `sorry`, no
`admit` and no new axioms. The mathematics itself is standard and KNOWN (Wilson 1974; Osterwalder
and Seiler 1978; Gattringer and Lang 2010). What is ours is the machine-checked formalisation. The
results are elementary. None is a step towards the mass gap by itself; they are the foundations
every later formal result will rest on.

## 1. What Mathlib already has, and what was missing

| Needed | In Mathlib? | Notes |
|---|---|---|
| SU(N) as a group | Yes: `Matrix.specialUnitaryGroup` | Group structure, inverse = conjugate transpose |
| U(N), unitary elements | Yes: `Matrix.unitaryGroup`, `unitary` | Topological group instance for `unitary R` |
| Trace and `tr(AB) = tr(BA)` | Yes: `Matrix.trace_mul_comm` | |
| Entries of a unitary matrix have norm ≤ 1 | Yes: `entry_norm_bound_of_unitary` | |
| Haar measure on locally compact groups | Yes: `MeasureTheory.Measure.haarMeasure` | Normalised by a chosen compact set |
| Finite products of measures | Yes: `MeasureTheory.Measure.pi` | |
| Periodic lattice ℤ/L, finite graphs | Yes: `ZMod L`, `SimpleGraph` | We use `Fin d → ZMod L` directly |
| **SU(N) is a topological group** | **No** | Proved here (`Compact.lean`) |
| **SU(N) (or U(N)) is compact** | **No** | Proved here (`SU.isCompact`) |
| SU(N) is second countable | Not found automatically | Instance stated explicitly (`Measure.lean`) |
| Lattice gauge theory of any kind | **No** | Everything in `Lattice.lean` and `Measure.lean` is new |
| Lie algebra su(N), exponential map | Partly (general Lie algebras exist) | Not needed yet |

## 2. Definitions, in plain English, checked against the textbook

| Lean name | Plain English | Matches standard definition? |
|---|---|---|
| `Site d L := Fin d → ZMod L` | Points of a d-dimensional grid of side L with periodic (wrap-around) edges: the discrete torus (ℤ/Lℤ)^d | Yes. Note: for L = 1 or 2 the torus is degenerate (x + e_μ can equal x or x − e_μ). The theorems remain true there, but physics needs L ≥ 3 |
| `Site.step x μ` | The neighbour x + e_μ, wrapping round | Yes |
| `GaugeField d L G := Site → Fin d → G` | One group element on every link (x, x + e_μ) | Yes. Reversed links carry the inverse implicitly, as in Gattringer and Lang (2010), Section 2.2 |
| `plaquette U x μ ν` | U_μ(x) U_ν(x+μ) U_μ(x+ν)⁻¹ U_ν(x)⁻¹: the product around the elementary square | Yes, exactly the standard plaquette |
| `gaugeTransform g U` | U_μ(x) ↦ g(x) U_μ(x) g(x+μ)⁻¹ | Yes |
| `IsClassFunction f` | f(g h g⁻¹) = f(h) for all g, h | Yes |
| `planes d` | Pairs μ < ν, so each plaquette is counted once | Yes |
| `wilsonAction f β U` | β Σ_x Σ_{μ<ν} (1 − f(U_p)) | Yes. With f = Re tr / N this is exactly the standard Wilson action β Σ_p (1 − (1/N) Re tr U_p) |
| `SU N` | Complex N × N matrices with U*U = 1 and det U = 1 | Yes (Mathlib's definition) |
| `reTr N U` | Re(tr U) / N | Yes. For N = 0 it returns 0 (degenerate case, harmless) |
| `haarSU N` | Haar measure on SU(N) normalised to total mass 1 | Yes. It is left invariant by construction; right invariance is true for compact groups but **not yet proved in Lean** |
| `linkMeasure d L N` | Independent Haar-distributed group elements on every link | Yes |
| `boltzmann`, `partitionFunction`, `yangMillsMeasure` | exp(−S), Z = ∫ exp(−S) dU, and Z⁻¹ exp(−S) dU | Yes. This is the lattice Yang-Mills measure on a finite periodic lattice, as in Osterwalder and Seiler (1978) and Chatterjee (2018) |

## 3. Theorems (OURS AND VERIFIED), stated in plain English

| Lean theorem | Plain English statement | Could it be weaker than intended? |
|---|---|---|
| `plaquette_gaugeTransform` | After a gauge transformation, each plaquette equals g(x) · (old plaquette) · g(x)⁻¹ | No. It holds for every group, every lattice and every field |
| `wilsonAction_gaugeTransform` | For any class function f, the Wilson action is unchanged by every gauge transformation | No. The hypothesis "f is a class function" is genuinely needed and is satisfied by Re tr (next row) |
| `reTr_isClassFunction` | Re tr(g h g⁻¹)/N = Re tr(h)/N in SU(N) | No |
| `abs_reTr_le_one` | −1 ≤ Re tr(U)/N ≤ 1 for U in SU(N) | No (this is your Exercise 3 for general N) |
| `wilsonActionSU_gaugeTransform` | **The SU(N) Wilson action is gauge invariant**, for every N, d, L ≥ 1, β | No |
| `wilsonActionSU_nonneg` | The action is ≥ 0 when β ≥ 0 | No |
| `wilsonActionSU_one` | The action is 0 for the trivial field U = 1 (N ≥ 1) | No |
| `SU.isCompact` and the `CompactSpace (SU N)` instance | **SU(N) is compact**, with the topology inherited from complex matrices | No. This fills a gap in Mathlib |
| `continuous_wilsonActionSU` | The action depends continuously on the gauge field | No |
| `abs_wilsonActionSU_le` | \|S(U)\| ≤ 2 \|β\| × (number of plaquettes) | No |
| `partitionFunction_pos`, `partitionFunction_ne_top` | 0 < Z < ∞ for every real β | No |
| `yangMillsMeasure_isProbability` | **The lattice Yang-Mills measure is a probability measure** for every N, d, L ≥ 1 and every real β | Possible gap: we have not proved the measure is gauge invariant, nor that `haarSU` is right invariant. The statement says exactly "total mass 1", nothing more |

## 4. `#print axioms` output (from `lake build`, 9 December 2026)

```
'YangMills.plaquette_gaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilsonAction_gaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.reTr_isClassFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.abs_reTr_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilsonActionSU_gaugeTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilsonActionSU_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilsonActionSU_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.SU.isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.instCompactSpaceSubtypeMatrixFinComplexMemSubmonoidSU' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.continuous_wilsonActionSU' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.abs_wilsonActionSU_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.partitionFunction_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.partitionFunction_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.yangMillsMeasure_isProbability' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only the three standard axioms appear. A text search of the project finds no `sorry`, `admit` or
`axiom` declarations.

## 5. Honest significance

- **New:** as far as we know, no lattice gauge theory had been formalised in Mathlib, and compactness
  of SU(N) was missing. (An unrefereed 2026 Zenodo document by A. Novickis claims a Lean
  formalisation for U(1); we have not seen it. See the reading list.)
- **Not new mathematically:** every statement is textbook material.
- **Next:** gauge invariance of the measure (needs left and right invariance of Haar measure on
  SU(N)), then a first genuine theorem from the literature (Prompt 2.6).
