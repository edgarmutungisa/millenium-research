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
| B | Strong-coupling **area law** in 4D (KNOWN, Osterwalder–Seiler 1978) | DONE for planar rectangles (§9) | every link of S ∪ W must be covered twice; surface counting (connected plaquette sets) |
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

**All four items are now done** (§9). Item 3, the lattice-animal count, did not need spanning
trees in the end. An induction that removes one link at a time does the job (`Animals.lean`).

**Honest assessment.** Items 1, 2 and 4 are routine but long. Item 3 is a real formalisation
project. All of this reproduces KNOWN results. Beating the literature would mean, for example, a
better β-range or a new regime. That is a separate research question and is marked CONJECTURE /
IDEA until something is proved.

## 9. Stage B complete: area law for rectangular loops in 4D (2026-12-10)

### The theorem (OURS AND VERIFIED, `AreaLaw4D.lean`)

`wilson_rect_area_law_4D`. Take SU(N) with N ≥ 2 on the periodic lattice (ℤ/L)⁴. Let W be the
a × b rectangle in the plane of directions 0 and 1, with one corner at the origin, a < L and
1 ≤ b < L. Write q = 1 − e^(−2|β|). If 192 q ≤ 1, then

  |E[tr W]| ≤ N · 4^(a+b) · (192 q)^(a · min(b, L − b)).

The general version `wilson_rect_area_law` works in any dimension d + 2 ≥ 2. It replaces 192 by
1/w for any w with (1 + 16w)^(2(d+1)) ≤ 2 and q ≤ w.

### In plain English

When the coupling β is small, the average of a rectangular Wilson loop decays like the exponential
of minus its area. The constant in front (4^(a+b)) grows only with the perimeter, and nothing
depends on the size L of the lattice except the cap min(b, L − b). On a torus the loop bounds two
surfaces, one on each side, and the smaller one counts. Once L ≥ 2b the exponent is exactly the
area a·b. This area-law decay is the lattice signature of confinement at strong coupling. It is
KNOWN (Osterwalder and Seiler, Ann. Phys. 110 (1978) 440–471, doi:10.1016/0003-4916(78)90039-8).

### How it is weaker than what is known, or than one might read into it

1. **Tiny coupling range.** We need 192 q < 1 for decay, which means |β| below about 0.0026. The
   constants were chosen for a short proof, not optimised. The literature reaches larger β.
2. **Rectangles only.** These are planar rectangles in the (0,1) plane with a corner at the
   origin. Translation invariance and other planes would extend this but are not formalised. General
   loops (minimal spanning surface) are not covered.
3. **We define the loop ourselves.** `rectWord` lists the links bottom, right, top (reversed),
   left (reversed). Lean checks the theorem for this word. It does not check that the word is "a
   closed loop" in any abstract sense. That is clear by reading the definition, but it is not a
   theorem.
4. **Finite volume.** Every statement is for a fixed finite L. The bound is uniform in L, but no
   infinite-volume limit is constructed (Stage D).
5. **Not a mass gap and not the continuum.** An area law at strong coupling says nothing about
   the continuum limit, which needs weak coupling. The Clay problem is untouched.

### How the proof works

1. *Expansion.* e^(β Re tr U_p) = e^(−|β|)(1 + g_p) with 0 ≤ g_p ≤ e^(2|β|) − 1. Expanding
   ∏(1 + g_p) gives a sum over sets S of "active" plaquettes.
2. *Polymer.* The loop's cluster is the smallest link set that contains the loop and absorbs every
   active plaquette touching it. The polymer of S is the set of active plaquettes touching that
   cluster (`polymer`).
3. *Cut* (`rect_cut`). Pick a column i, a free inside row y and a free outside row y′. Multiply the
   direction-0 links in column i with row in (y, y′] by a centre element of SU(N), at every value
   of the third and fourth coordinates. Haar measure does not change. The loop picks up
   ω = e^(2πi/N) ≠ 1, and only (0,1)-plaquettes in rows y and y′ of column i change. So if the
   polymer misses both rows, the term is zero. A surviving polymer therefore fills, in every column,
   all inside rows or all outside rows. Hence it has at least a · min(b, L − b) plaquettes
   (`card_ge_of_occ`).
4. *Counting without trees* (`growSum_le`). Let s be the most links a plaquette has (4) and D the
   most plaquettes a link lies in (2(d+1) = 6 in 4D). If (1 + w K^s)^D ≤ K, then the w-weighted
   number of plaquette sets growing from a set X of links is at most K^|X|, whatever the volume.
   The induction removes one link e of X. The plaquettes containing e are chosen freely (at most
   D of them), their links join X, and the rest grows from the new set. This is the mechanism of
   the Kotecký–Preiss criterion (Commun. Math. Phys. 103 (1986) 491–498, doi:10.1007/bf01211762),
   rewritten for this setting.
5. *Assembly* (`area_law_bound`). Only polymers with at least n = a·min(b, L−b) plaquettes survive.
   Each contributes at most q^|Γ| times the partition function. Summing with step 4 at K = 2 gives
   (q/w)^n · 2^|W|.

### Axiom audit (full `lake build`, 18,413 jobs, all succeeded)

```
'YangMills.grows_step'              depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.growSum_le'              depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.growSum_tail_le'         depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.grows_polymer'           depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.area_law_bound'          depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.evalG_twist'             depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.plaquette_twist'         depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.twCount_rect'            depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.gW_cut_twist'            depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.card_ge_of_occ'          depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.rect_cut'                depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilson_rect_area_law'    depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.wilson_rect_area_law_4D' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no `admit`, no new axioms.

### Prior formalisations (search of 2026-12-10)

A first search (alphaXiv, web, Lean Reservoir) found two relevant pieces of work:

- **`lgt` (GitHub repository mrdouglasny/lgt; authorship not checked), Lean 4.** It covers U(n)
  Wilson lattice gauge theory on (ℤ/Nℤ)^d, d ≥ 2, with a **strong-coupling mass gap** proved by
  the Dobrushin uniqueness method. That is exponential decay of plaquette–plaquette correlations
  for β < 1/(32n(d−1)), and the README reports a clean axiom audit. We cloned it and searched
  it: it contains **no Wilson-loop area law**. So our planned Stage C is already done there, by a
  different method.
- **arXiv 2611.38488 (2026), "Area law for three-dimensional U(1) lattice gauge theory with the
  Wilson action at every coupling".** It claims a Lean-checked area law for the *abelian* group
  U(1) in *three* dimensions. We have not read or verified it. It is a different group and
  dimension from ours.

Conclusion, stated carefully: we found no earlier machine-checked area law for a non-abelian
group in four dimensions. The search was not exhaustive, so this is not a priority claim.

### Next: Stage C (mass gap at strong coupling), now reconsidered

`lgt` already has a Lean-checked strong-coupling mass gap (see above). Repeating it would add
little. The cluster-expansion route sketched below would still be a different proof, with
different constants and SU(N) instead of U(n), but it is lower priority.

`growSum_le` is the counting half of a cluster expansion. The mass gap needs, in addition, the
decay of correlations between two distant gauge-invariant observables. The same twist and
factorisation tools give "terms vanish unless one polymer connects both observables". Counting
such polymers with `growSum_tail_le` should give exponential decay in the distance. The ratio
with the partition function is the delicate part, because the normalisation does not factor as
simply as for a single loop.

## 10. Strengthened 4D area law (2026-12-10, late)

**OURS AND VERIFIED** (`wilson_rect_area_law_4D`, audit clean):

  |E[tr W]| ≤ N · (9/4)^(a+b) · (49 q)^(a · min(b, L − b)),  whenever 49 q ≤ 1,

for every a × b rectangle in the (0,1) plane **with its corner at any site x0** of (ℤ/L)⁴.

Changes from §9:
1. *Any position.* The loop word, the cut set and the counting now use coordinates relative to
   x0. No translation-invariance argument was needed. The same proof works directly.
2. *Better constant (192 → 49).* In the counting induction, the plaquettes removed with link e
   all contain e. So each brings at most 3 new links, not 4 (`card_linksOf_erase_le`). The
   condition becomes (1 + w K³)^Δ ≤ K. With K = 3/2 and w = 1/49 it holds in 4D (Δ = 6). The
   β-range grows from |β| < 0.0026 to |β| < 0.0103.
3. The general theorem `wilson_rect_area_law` now takes any K ≥ 1 and w with
   (1 + w K³)^{2(d+1)} ≤ K.

Still not covered: rectangles in other coordinate planes (needs relabelling of directions), and
non-rectangular loops. The β-range is still far from optimal. The main loss is the crude weight
e^{2|β|} − 1 in place of a character expansion.
