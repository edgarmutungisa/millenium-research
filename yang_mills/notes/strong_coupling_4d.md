# Four dimensions: a strong-coupling engine in Lean

Author: Mutungisa Edgar
Date: 2026-12-10
Lean files: `yang_mills/lean/YangMills/StrongCoupling.lean`, `StrongCouplingTorus.lean`

## 1. Why this route

No method known to anyone reaches the continuum four-dimensional theory the Clay problem asks
for. In four dimensions the rigorous results that do exist are on the lattice at strong coupling
(small β). The founding paper is KNOWN: K. Osterwalder and E. Seiler, "Gauge field theories on a
lattice", Annals of Physics 110 (1978) 440–471, doi:10.1016/0003-4916(78)90039-8. It proves
confinement (an area law) and a mass gap at small β in any dimension. None of it was in Mathlib.
This file builds the first layer of that machinery and proves a first four-dimensional theorem
with it.

## 2. The theorem

**OURS AND VERIFIED** (Lean 4 + Mathlib, no `sorry`, no `admit`, no new axioms):

```lean
theorem wilson_loop_strong_coupling_4D (hN : 2 ≤ N) (β : ℝ)
    (ℓ : List (SU N ⊕ (Site 4 L × Fin 4))) (hnd : (varsG ℓ).Nodup) (o : Site 4 L × Fin 4 → Bool) :
    ‖∫ V, obs ℓ o (fun e => V e.1 e.2) ∂(yangMillsMeasure 4 L N β)‖ ≤
      N * 6 ^ (varsG ℓ).toFinset.card *
        (1 - Real.exp (-2 * |β|)) ^ ((varsG ℓ).toFinset.card / 4)
```

The general-dimension version `wilson_loop_strong_coupling` has `2(d−1)` in place of `6`.

**Plain English.**
- Setting: the SU(N) lattice Yang–Mills measure (Wilson action) on the four-dimensional periodic
  lattice (ℤ/L)⁴, with N ≥ 2 and any real β.
- Observable: any Wilson loop in which every link is used at most once. The loop may also contain
  fixed SU(N) matrices.
- Conclusion: |E[tr W]| ≤ N · 6^|W| · q^⌊|W|/4⌋, where |W| is the number of links and
  q = 1 − e^(−2|β|).
- Meaning: when 6⁴·q < 1, roughly |β| < 3.9 × 10⁻⁴, the bound decays exponentially in the
  length of the loop. That is a perimeter law, proved with constants that do not depend on the
  lattice size L.

## 3. How it is weaker than what is known, and what it does not say

- **Perimeter, not area.** Osterwalder and Seiler prove an area law at strong coupling. Our bound
  decays with the length of the loop, not the enclosed area. It is weaker. It does not show
  confinement.
- **The β range is tiny and not optimised.** The constant 6 and the exponent |W|/4 are crude.
- **Not a mass gap.** A mass gap is exponential decay of correlations between distant
  observables. This theorem bounds single Wilson loops only.
- **Lattice only, fixed spacing, strong coupling.** The continuum limit needs β → ∞ (weak
  coupling), where this expansion fails. **This does not address the Clay problem.** It is the
  first verified piece of the only rigorous four-dimensional technology that exists.
- **What is covered.** For d = 4 the statement is unconditional in L (any L ≥ 1) and covers every
  loop that uses each link at most once.

## 4. The engine (dimension-free, reusable)

| Lean theorem | Plain statement |
|---|---|
| `meanMat_haarSU_eq_zero` | For N ≥ 2, the Haar average of an SU(N) matrix is 0 (centre symmetry) |
| `integral_obs_mul_eq_zero` | A link used once in the loop, and nowhere else in the integrand, integrates the loop to 0 |
| `sum_supset_prod`, `prod_ite_le` | Summing plaquette subsets that contain Γ costs at most q^|Γ| |
| `strong_coupling_bound` | Abstract lattice: ‖∫ tr W ∏(1+g_p)‖ ≤ N (Σ_c q^|image c|) ∫ ∏(1+g_p) |
| `sum_choices_le` | Counting: Σ_c q^|image c| ≤ K^|W| q^(|W|/m) |
| `card_plaq_containing_le` | On (ℤ/L)^d each link lies in at most 2(d−1) plaquettes |
| `exp_neg_action_eq` | e^(−S) = const · ∏_p (1 + g_p), with 0 ≤ g_p ≤ e^(2|β|) − 1 |
| `integral_yangMills_eq` | Yang–Mills expectations as a ratio of integrals over link space |

The engine works for any finite set of links and plaquettes, so it is not tied to dimension 4 or
to the torus.

## 5. Proof idea

1. Write each plaquette weight as e^(β Re tr U_p / N) = e^(−|β|)(1 + g_p), with
   0 ≤ g_p ≤ e^(2|β|) − 1.
2. Expand ∏(1 + g_p) as a sum over sets S of "active" plaquettes.
3. If some link of W lies in no active plaquette, integrate that link first. It appears exactly
   once, so its Haar average, which is zero, kills the term.
4. Surviving sets S must cover every link of W. Each such S contains the image of a choice
   function c, which picks for every link a plaquette containing it.
5. Summing over all S that contain a fixed set Γ costs at most q^|Γ| times the full partition
   function, because g/(1+g) ≤ q pointwise. This step needs no cluster expansion.
6. Counting: there are at most (2(d−1))^|W| choice functions, and each has image of size at
   least |W|/4.

## 6. Axiom audit (`lake build`, 18,403 jobs, all succeeded)

```
'YangMills.meanMat_haarSU_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.integral_obs_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.strong_coupling_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.sum_choices_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.card_plaq_containing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.exp_neg_action_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.integral_yangMills_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilson_loop_strong_coupling' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilson_loop_strong_coupling_4D' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Roadmap for the 4D programme (honest)

| Stage | Target | Status | Main new tool needed |
|---|---|---|---|
| A | Strong-coupling perimeter bound, any d | DONE (this note) | expansion over active plaquettes |
| B | Strong-coupling **area law** in 4D (KNOWN, Osterwalder–Seiler 1978) | next | every link of S ∪ W must be covered twice; surface counting (connected plaquette sets) |
| C | Strong-coupling **mass gap** in 4D: exponential clustering of gauge-invariant correlations (KNOWN, Osterwalder–Seiler 1978) | planned | polymer / cluster expansion with a Kotecký–Preiss-type convergence criterion |
| D | Uniformity in the volume and the infinite-volume limit at strong coupling | planned | Gibbs-measure limits; uniqueness |
| E | Weak coupling, continuum limit, Osterwalder–Schrader axioms in 4D | **OPEN problem** (the Clay problem itself) | unknown; no existing method reaches it |

Stages A to D are KNOWN mathematics that has never been machine-checked. Formalising them is
real, publishable work, but it does not solve the Millennium problem. Stage E is the open problem.
Any idea offered for it must be labelled CONJECTURE / IDEA until proved.

## 8. Stage B in progress: the 4D area law (2026-12-10)

**Done (OURS AND VERIFIED, `Twist.lean`, audit clean):**
- `twist_measurePreserving`: multiplying any set of links by a fixed SU(N) element preserves
  product Haar measure.
- `integral_eq_zero_of_twist`: if a twist multiplies the integrand by a constant c ≠ 1, the
  integral is 0. With a centre element this is the "every surviving surface must cross the cut"
  mechanism.
- `integral_mul_of_local`: functions of disjoint sets of links are independent under product Haar
  measure. This is what lets plaquette clusters that are not connected to the loop cancel.

- `clusterLinks_closed`, `integral_term_factor`: the cluster of the loop, and the factorisation of
  every expansion term into the cluster part times the rest.
- `integral_term_eq_zero_of_twist`: a term vanishes if some centre twist multiplies the loop by
  c ≠ 1 and leaves every active plaquette in the loop's cluster unchanged.

**Still to build, in order:**
1. *(DONE 2026-12-10, `Cluster.lean`.) Cluster of the loop.* Define the smallest set of links that contains the loop and is closed
   under "a plaquette of S touches it, so add its four links". Factorise the integrand into the
   cluster part and the rest (uses `integral_mul_of_local`).
2. *Cut geometry on (ℤ/L)⁴.* For a planar a × b rectangle, column i, an inside row y and an
   outside row y′, twist the direction-0 links in column i with second coordinate in the cyclic
   interval (y, y′], at all (z, w). The loop picks up ω^(−1); only the (0,1)-plaquettes in rows y
   and y′ of column i change. So every surviving cluster has, in each column, either all b
   inside rows or all L − b outside rows. That gives size at least a · min(b, L − b).
3. *Lattice animals.* The number of connected plaquette sets of size n touching the loop is at
   most |W| · C^n for an explicit C. This needs a spanning-tree encoding. It is the hardest piece
   to formalise, and it is also needed for the mass gap (Stage C).
4. *Assembly.* |E[tr W]| ≤ N · |W| · Σ_{n ≥ a·min(b, L−b)} (C q)^n, which is uniform in L when
   C q < 1. This is the strong-coupling area law of Osterwalder and Seiler (1978).

**Honest assessment.** Items 1, 2 and 4 are routine but long. Item 3 is a real formalisation
project. All of this reproduces KNOWN results. Beating the literature would mean, for example, a
better β-range or a new regime. That is a separate research question and is marked CONJECTURE /
IDEA until something is proved.
