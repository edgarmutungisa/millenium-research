# The SU(N) Wilson loop in two dimensions

Author: Mutungisa Edgar
Date: 2026-12-10
Lean files: `yang_mills/lean/YangMills/{Commutant, Mean, Update, Word, Joint, Loop, Curry, NonAbelian2D}.lean`

## 1. The result

**KNOWN.** In two-dimensional lattice gauge theory with the Wilson action and free boundary, the
expected trace of a Wilson loop decays as a fixed number raised to the power of the enclosed area.
This is the classical exact solution of Gross and Witten, Phys. Rev. D 21 (1980) 446, also
reviewed in Drouffe and Zuber, Phys. Rep. 102 (1983) 1–119 (doi:10.1016/0370-1573(83)90034-0).

**OURS AND VERIFIED** (Lean 4 + Mathlib, no `sorry`, no `admit`, no new axioms):

```lean
theorem integral_trace_wilsonNA (hN : N ≠ 0) (β : ℝ) (L T : ℕ) :
    ∫ U, trace ((wilsonNA U : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(ym2 (haarSU N) β (reTr N) L T) =
      N * ((∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ)
        ∂(plaqDist (haarSU N) β (reTr N))) / N) ^ (T * L)
```

## 2. What the statement says, in plain English

Take a rectangle of L × T plaquettes with open edges (not a torus). Put an SU(N) matrix on every
link. Weight each configuration by `exp(β · Re tr(U_p) / N)` for every plaquette p, normalised to a
probability measure (`ym2`). Multiply the link matrices in order around the outer boundary of the
rectangle (`wilsonNA`: bottom row left to right, right column upwards, top row right to left,
left column downwards). Then the average trace of that product equals N times w to the power of
the area T·L, where w is the average of tr(U)/N for a single plaquette under the one-plaquette law
`z⁻¹ exp(β Re tr U / N) dU`.

## 3. How it is weaker than, or different from, the textbook result

- **Rectangular loops only.** Since 2026-12-10 (section 7) any rectangle inside the lattice is
  covered, not only the outer boundary. Loops of other shapes (non-rectangular, self-crossing)
  are not covered.
- **Free boundary only.** On a torus the plaquettes are not independent and the formula changes.
- **Fundamental representation only.** We compute E[tr W], not other characters of W.
- **Area law.** Proved on 2026-12-10 for N ≥ 2 (section 7). For N = 1 the group is trivial and
  there is no decay, so the hypothesis N ≥ 2 is necessary.
- **N ≠ 0** is assumed; for N = 0 both sides are trivial anyway.
- **Two dimensions.** This says nothing about four dimensions, the continuum limit or a mass gap.
  Two-dimensional Yang-Mills has no propagating gluons; it is exactly solvable for that reason.

## 4. How the proof works

1. *Commutant* (`commute_SU_eq_smul_one`). A matrix commuting with every SU(N) matrix is c·1. The
   proof uses diagonal sign matrices and signed permutation matrices, both inside SU(N).
2. *Mean matrix* (`meanMat_plaqDist`). The one-plaquette law is unchanged by conjugation U ↦ hUh⁻¹,
   so its mean matrix commutes with SU(N), hence equals w·1 with w = E[tr U]/N.
3. *Word integration* (`integral_trace_evalW`). If independent variables each have mean w·1, and each
   occurs at most once in a product, then they can be replaced one at a time by w·1 inside the
   trace of the product.
4. *Joint law* (`ym2_map_skew2`). The horizontal links, the left-most vertical links and all the
   plaquettes are independent; the plaquettes have the one-plaquette law.
5. *Group identity* (`wilsonNA_eq_evalG`). Along row t, the right-hand vertical link equals
   R_t⁻¹ Q_t v_t R_{t+1}, where R_t is the row product, v_t the left-hand vertical link and
   Q_t a product of conjugated plaquettes A p A⁻¹. Telescoping the rows gives
   W = Q_0 v_0 Q_1 v_1 ⋯ Q_{T−1} v_{T−1} (v_0 ⋯ v_{T−1})⁻¹, with each plaquette exactly once
   (`nodup_varsG_wordG`, `length_varsG_wordG`).
6. *Collapse.* With every plaquette replaced by w·1, each Q_t becomes w^L·1 and the v's cancel, so
   the trace is N w^(TL).

A side note: this route avoids Schur orthogonality of characters, which Mathlib has only for
finite groups. The commutant argument is enough for the fundamental representation.

## 5. Axiom audit (`lake build`, 2026-12-10)

```
'YangMills.row_identity' depends on axioms: [propext]
'YangMills.telescope' depends on axioms: [propext]
'YangMills.measurePreserving_curry_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.nodup_varsG_wordG' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.length_varsG_wordG' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilsonNA_eq_evalG' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.integral_trace_wilsonNA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Full build: `Build completed successfully (18395 jobs)`. A search for `sorry`, `admit` and `axiom`
in `YangMills/` finds nothing.

## 6. The area law and interior loops (added 2026-12-10)

**OURS AND VERIFIED** (`AreaLawSU.lean`, `SubLoop.lean`):

```lean
theorem norm_plaqMean_SU_lt_one (hN : 2 ≤ N) (β : ℝ) :
    ‖(∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ) ∂(plaqDist (haarSU N) β (reTr N))) / N‖ < 1

theorem area_law_SU (hN : 2 ≤ N) (β : ℝ) (L T : ℕ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ‖∫ U, trace ((wilsonNA U : SU N) : Matrix _ _ ℂ) ∂(ym2 (haarSU N) β (reTr N) L T)‖
        = N * q ^ (T * L)

theorem integral_trace_wilsonSub (hN : N ≠ 0) (β : ℝ) {L T a b x0 t0 : ℕ}
    (hx : x0 + a ≤ L) (ht : t0 + b ≤ T) :
    ∫ U, trace ((wilsonNA (subField hx ht U) : SU N) : Matrix _ _ ℂ)
        ∂(ym2 (haarSU N) β (reTr N) L T) = N * w ^ (b * a)

theorem area_law_SU_sub (hN : 2 ≤ N) ... : ∃ q, 0 ≤ q ∧ q < 1 ∧ ‖E[tr W_sub]‖ = N * q ^ (b * a)
```

*Plain English.*
- For SU(N) with N ≥ 2 and any real β, the one-plaquette average w = E[tr U]/N has |w| < 1.
- So the size of the expected Wilson loop is N·q^(area) with q < 1. It decays exponentially in
  the area. This is the area law (confinement in the sense of Wilson) for 2D lattice gauge theory.
- The same exact formula and area law hold for any a × b rectangle placed anywhere inside the
  L × T lattice, with lower left corner (x0, t0).

*Possible weaknesses checked.*
- The statement is about |E[tr W]|. It gives the exact value, not merely a bound.
- `subField hx ht U` really is the restriction of the field to the sub-rectangle. The hypotheses
  `x0 + a ≤ L` and `t0 + b ≤ T` say the sub-rectangle fits inside the lattice.
- The decay rate q depends on β and N but not on L, T or the position of the loop.
- q is not given explicitly. Gross and Witten express it through Bessel-function integrals; we
  have not formalised that.

*Proof ideas.*
- |w| < 1: |tr U| ≤ N for unitary U. Suppose |E tr U| = N. Then c·tr U = N for one unit
  number c and for every U, because the plaquette law gives positive mass to every open set.
  U = 1 forces c = 1. The SU(N) matrix diag(i, −i, 1, …, 1) has trace N − 2 ≠ N, a contradiction.
- Interior loops: move the base of each row from column 0 to column x0. The new base link
  equals (left factor)·(old base link)·(right factor). The factors depend only on the horizontal
  links and the plaquettes of the same row. Haar measure is invariant under multiplication on
  both sides, so the joint law does not change (`moveBase_measurePreserving`). The earlier word
  argument then applies to the plaquettes inside the sub-rectangle.

*Axiom audit (`lake build`, 18,399 jobs, all succeeded):*
```
'YangMills.norm_integral_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.norm_trace_SU_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.norm_plaqMean_SU_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.area_law_SU' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.measurePreserving_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.ym2_map_skewAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.integral_trace_wilsonSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.area_law_SU_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Next steps

- Write the 2D results up in LaTeX, in journal style.
- Optional extensions: other representations (needs characters and Schur orthogonality on
  compact groups); the torus, where plaquettes are not independent; an explicit Bessel-function
  formula for w in SU(2).
- None of these is a step towards the four-dimensional mass gap. They round off a self-contained
  paper on the formally verified 2D theory.
