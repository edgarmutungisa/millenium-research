# Prompt 2.6: Which known theorem to formalise, and how

Author: Mutungisa Edgar
Date: 9 December 2026

## 1. The candidates, honestly compared

| Candidate | Source | What it proves | What Lean would need that Mathlib lacks | Honest size |
|---|---|---|---|---|
| A. Bakry–Émery route | Shen, Zhu and Zhu, Comm. Math. Phys. 400 (2023) 805–851, arXiv:2204.12737 (read 9 Dec 2026) | SU(N), any d ≥ 2, \|β\| < 1/(16(d−1)): unique infinite-volume measure, log-Sobolev and Poincaré inequalities, exponential decay of correlations (Corollary 1.6, "Mass gap") | Riemannian metrics on Lie groups, Ricci curvature, Laplace–Beltrami operator, Brownian motion and SDEs on manifolds, the Bakry–Émery theorem. None of these exists in Mathlib in usable form | Years. Out of reach as a first target |
| B. Cluster expansion | Osterwalder and Seiler, Ann. Physics 110 (1978) 440–471; Seiler, Lecture Notes in Physics 159 (1982) | Strong coupling, any d: convergent expansion, exponential clustering (mass gap), confinement | Polymer/cluster expansion machinery and lattice animal counting. SZZ (p. 2) note that OS78 only *sketched* the convergence proof, so we would first have to write a full proof ourselves from Seiler's book | 6 to 18 months of formalisation, after we have read Seiler |
| C. Dobrushin uniqueness | Dobrushin's method; Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter 1988, doi:10.1515/9783110850147 | Would give uniqueness and decay at small β | General Dobrushin comparison theorem. **SZZ (p. 6) state this argument "has not been carried out in detail for lattice Yang Mills in the literature"** | Not a known theorem. CONJECTURE / IDEA, see Section 6 |
| D. Exact 2D solution | Gross and Witten, Phys. Rev. D 21 (1980) 446 (reprint verified: doi:10.1142/9789814365802_0037); Drouffe and Zuber, Phys. Rep. 102 (1983) 1–119, doi:10.1016/0370-1573(83)90034-0 | In two dimensions with free boundary, the plaquette variables are independent; hence correlations of observables on disjoint plaquette sets vanish (an "infinite" mass gap), and for U(1) the Wilson loop is exactly w^Area (area law) at every β | Only measure theory we already have: Haar invariance, product measures, Fubini | Weeks to about two months |
| Warm-ups | Elitzur, Phys. Rev. D 12 (1975) 3978–3982, doi:10.1103/physrevd.12.3978 | Gauge invariance of the measure; the average of a single link matrix is zero | Two-sided Haar invariance (done, see below) | Days |

**Choice.** Warm-ups first, then candidate D. Candidate B is the right *second* target, after D.

**Why D, and its blunt limitation.** D is a genuine, published theorem with mass-gap and confinement
content, and every step can be checked with tools Mathlib already has. But it is two-dimensional.
Two-dimensional Yang-Mills is exactly solvable and has no propagating gluons; nothing in D says
anything about four dimensions. It builds infrastructure (change of variables on product Haar
measure, gauge fixing, Wilson loops) that B and every later step will reuse. It is not progress on
the Clay problem itself.

## 2. Informal proof of the target theorem (KNOWN; our write-up)

**Setting.** G is a compact group with normalised Haar measure dg; f : G → ℝ is a continuous class
function (for SU(N), f = Re tr/N; for U(1), f(e^{iθ}) = cos θ); β ∈ ℝ.

The lattice is the open rectangle with vertices (x, t), 0 ≤ x ≤ L, 0 ≤ t ≤ T (no periodic wrap).
- Horizontal links h(x, t) from (x, t) to (x+1, t), for 0 ≤ x < L, 0 ≤ t ≤ T.
- Vertical links v(x, t) from (x, t) to (x, t+1), for 0 ≤ x ≤ L, 0 ≤ t < T.
- Plaquette p(x, t), for 0 ≤ x < L, 0 ≤ t < T, carries
  P(x, t) = h(x, t) · v(x+1, t) · h(x, t+1)⁻¹ · v(x, t)⁻¹.

The measure is μ(dU) = Z⁻¹ ∏_p exp(β f(P_p)) ∏_links dg.

**Theorem D.** Under μ, the family (P(x, t)) of plaquette variables is independent, and each P(x, t)
has law ν_β(dg) = z⁻¹ exp(β f(g)) dg, where z = ∫ exp(β f) dg.

*Proof.*
1. Split the links into the "tree" links (every vertical link, plus the bottom row h(·, 0)) and the
   "free" links (h(x, t) with t ≥ 1). The tree links form a spanning tree of the rectangle:
   (L+1)T + L = (L+1)(T+1) − 1 edges.
2. Fix the tree links. Row by row, for t = 0, 1, …, T−1, the map h(x, t+1) ↦ P(x, t) is
   g ↦ a · g⁻¹ · b, with a = h(x, t) v(x+1, t) and b = v(x, t)⁻¹ already fixed (they depend only on
   tree links and lower rows). Inversion, left multiplication and right multiplication each preserve
   Haar measure (two-sided invariance, proved in `YangMills/Haar.lean`). So, conditional on
   everything below, P(x, t) is Haar distributed whenever h(x, t+1) is.
3. Because each step depends only on earlier rows, the whole map (free links) ↦ (plaquettes) is
   "triangular". Applying step 2 row by row (Fubini, with Mathlib's skew-product lemma
   `MeasurePreserving.skew_product`), the image of product Haar measure on the free links is product
   Haar measure on the plaquettes, for every fixed value of the tree links.
4. The weight ∏_p exp(β f(P_p)) depends only on the plaquettes. So for any bounded function F of the
   plaquettes, ∫ F dμ = Z⁻¹ ∫ d(tree) ∫ F(P) ∏_p exp(β f(P_p)) ∏_p dP_p. The inner integral does not
   depend on the tree links, and the tree integral has total mass 1. The result is the product
   measure ∏_p ν_β. ∎

**Corollary D1 (exact decay of correlations).** If F depends only on the plaquettes in a set A and H
only on those in a disjoint set B, then Cov_μ(F, H) = 0. Every gauge-invariant local observable in
2D with free boundary is a function of plaquette variables, so all connected correlations between
separated regions vanish: the "mass gap" is infinite. (We will state the Lean theorem for functions
of plaquettes, which is weaker than "all gauge-invariant observables"; the gap is noted in the
statement review.)

**Corollary D2 (area law for U(1)).** For G = U(1), the group is commutative, so the Wilson loop
around a rectangle R telescopes to W_R = ∏_{p ∈ R} P_p (a discrete Stokes theorem). By independence,
E[W_R] = w^{|R|}, with w = ∫ cos θ e^{β cos θ} dθ / ∫ e^{β cos θ} dθ = I₁(β)/I₀(β). Since |w| < 1 for
every finite β, the string tension σ = −ln w is strictly positive: confinement at every coupling in
2D. This matches the Prompt 2.4 simulation (Creutz ratio 0.1470 ± 0.0014 against exact 0.1467 at β = 2).

**Non-abelian area law (later).** For SU(N), the Wilson loop is a conjugated product of plaquettes.
Proving E[tr W_R / N] = w^{|R|} needs Schur orthogonality of characters, which Mathlib has for
finite groups only. This is a later lemma, not part of the first target.

## 3. Lemmas and difficulty

Difficulty: E = under a day, M = a few days to a week, H = several weeks. "Done" means compiled
with no `sorry` and `#print axioms` showing only the three standard axioms.

| # | Lemma | Difficulty | Status |
|---|---|---|---|
| W1 | Normalised Haar on a compact group is right-invariant and inversion-invariant | M | **Done 2026-12-09** (`Haar.lean`) |
| W2 | Gauge transformations preserve the product Haar measure on links | M | **Done 2026-12-09** (`Gauge.lean`) |
| W3 | Gauge invariance of the lattice Yang-Mills measure | M | **Done 2026-12-09** |
| W4 | Elitzur: E[U_e] = 0 for SU(N), N ≥ 2 (use the centre element ω·I, ω = e^{2πi/N}) | M | **Done 2026-12-09**, needs L ≥ 2 (see Section 7) |
| D0 | Open 2D rectangle: links, plaquettes, tree/free split | E | **Done 2026-12-09** (`TwoD.lean`: `Field2`, `plaq2`) |
| D1 | One row: g ↦ a g⁻¹ b preserves Haar | E | **Done** (`measurePreserving_sandwich`) |
| D2 | Triangular change of variables preserves product Haar (induction on rows, skew product) | H | **Done 2026-12-09** (`chainMap_measurePreserving`, `plaq2_measurePreserving`). Took one session, faster than estimated, because we triangularised along each row of vertical links instead of across rows |
| D3 | Law of the plaquette field = ∏ ν_β | M | **Done 2026-12-09** (`ym2_map_plaq2`, `ym2SU_map_plaq2`) |
| D4 | Zero covariance for disjoint plaquette sets | E–M | |
| D5 | Abelian discrete Stokes theorem for a rectangle | M | **Done 2026-12-09** (`prod_plaq2_eq_wilson2`), for the loop around the whole rectangle |
| D6 | U(1) as a compact group (Mathlib `Circle`), E[W_R] = w^{\|R\|} | M | **Done 2026-12-09** (`integral_char_wilson2` in general; `u1_area_law` for U(1) = Mathlib `Circle`). The identification w = I₁(β)/I₀(β) is not formalised |
| D7 | \|w\| < 1 for finite β, so σ > 0 | M | **Done 2026-12-09** (`norm_integral_char_lt_one`, `area_law_abelian`) |

## 4. Honest time assessment

- Warm-ups W1–W4: one to two weeks of sessions. W1 is already done.
- Theorem D with D1 and D2 for U(1): about one to two months. D2 is where the time goes: dependent
  changes of variables on product measures are routine on paper and fiddly in Lean.
- Non-abelian area law in 2D: two to three more months (characters and Schur orthogonality on
  compact groups must be built first).
- Strong-coupling mass gap in d ≥ 3 (candidate B): we must first write a complete proof from Seiler
  (1982). Formalising it is realistically 6 to 18 months of steady work. I will not promise less.
- Candidate A (Shen–Zhu–Zhu in Lean): years, because Mathlib lacks the Riemannian geometry.

So: weeks for the warm-ups, months for D, and a year or more for a real strong-coupling mass gap in
dimensions three and four. None of these is the Clay problem, which needs the continuum limit.

## 5. What has to be checked in each statement (rule 2)

- Theorem D is for the **open** rectangle. On the periodic torus the plaquettes are *not* independent
  (in the abelian case their product over the whole torus is 1). So D does not apply to our existing
  `yangMillsMeasure` on `(ℤ/Lℤ)^d`. A new definition of the open-boundary 2D measure is needed, and
  the statement review must say which lattice is meant.
- "Infinite mass gap" in D1 is literal only for functions of plaquettes. That is enough for every
  gauge-invariant observable in 2D with free boundary, but proving *that* reduction is a separate
  lemma (gauge fixing), which we may postpone. We will say so.

## 6. Ideas recorded, not claimed (CONJECTURE / IDEA)

- **Dobrushin route to a strong-coupling mass gap.** On a finite lattice, Dobrushin's comparison
  theorem bounds covariances by sums over paths of an influence matrix. For the Wilson action the
  influence of one link on another through a shared plaquette is at most of order |β| (each
  conditional density is exp(β Σ staples), and the influence is bounded by an oscillation of
  order 2|β| per plaquette). With 2(d−1) plaquettes through each link and 3 other links per
  plaquette, the row sums would be below 1 once |β| is smaller than roughly 1/(12(d−1)), up to
  constants we have not checked. SZZ state this has not been done in detail for lattice Yang-Mills.
  It would be discrete, finite-volume measure theory with no Riemannian geometry, so it may be the
  most Lean-friendly route to a genuine d ≥ 3 strong-coupling mass gap. Status: unchecked idea. It
  needs a literature check (it may exist in a form SZZ did not cite) and a careful paper proof first.

## 7. Statement review of the lemmas proved so far (rule 2)

| Lean theorem | Plain English | Weaker than intended? |
|---|---|---|
| `isMulRightInvariant_of_compact` | On any compact topological group, a left-invariant Haar measure with total mass 1 is also right-invariant | No |
| `isInvInvariant_of_compact` | The same measure is unchanged by g ↦ g⁻¹ | No |
| `linkMeasure_gaugeTransform` | Every gauge transformation maps the product Haar measure on links to itself | No |
| `yangMillsMeasure_gaugeTransform` | Every gauge transformation maps the lattice Yang-Mills measure (periodic lattice, any d, L ≥ 1, N, real β) to itself | No |
| `integral_link_entry_eq_zero` | **Elitzur's theorem for one link:** if N ≥ 2 and L ≥ 2, every matrix entry of a link variable U_μ(x) has mean zero under the Yang-Mills measure, at every β | Slightly narrower than Elitzur's full theorem, which covers every non-gauge-invariant local observable and the infinite-volume limit. The proof needs L ≥ 2: for L = 1 the link runs from x back to x, so the transformation only conjugates it and the argument fails. We have not checked whether the conclusion still holds at L = 1 (at β = 0 it does, because Haar averages of matrix entries vanish). N ≥ 2 is needed too: SU(1) is trivial |

`#print axioms` (9 December 2026): all five depend only on `[propext, Classical.choice, Quot.sound]`.

## 8. Statement review of Theorem D (rule 2)

**`ym2_map_plaq2`.** Plain English: let G be any compact, second countable topological group with
normalised Haar measure, f : G → ℝ any continuous function and β any real number. On the open
L × T rectangle, put the measure Z⁻¹ ∏_p exp(β f(U_p)) ∏_links dU. Then the joint law of the L·T
plaquette variables equals the product of L·T copies of z⁻¹ exp(β f(g)) dg. In words: **the
plaquettes are independent and each has the one-plaquette law.**

Checks against what we intended:
- *Weight convention.* We use exp(β f(U_p)) instead of exp(−β(1 − f(U_p))). The two differ by the
  constant exp(−β · #plaquettes), which cancels against Z, so the normalised measure is the same as
  the Wilson measure. Not weaker.
- *Boundary.* The theorem is for the open rectangle (free boundary). It says nothing about the
  torus, where it would be false. This is what Section 5 said we would prove.
- *f.* Any continuous f is allowed; we do not even need f to be a class function. This is more
  general than the Wilson case, not less. `ym2SU_map_plaq2` confirms that SU(N) with
  f = Re tr/N satisfies every hypothesis.
- *What it does not yet say.* It is stated as an equality of measures (the joint law of the
  plaquettes). We have not yet restated it in Mathlib's `iIndepFun` language, derived the zero
  covariance corollary D4, or proved the area law D5 to D7. A reader should not assume those are done.

`#print axioms` (9 December 2026): `chainMap_measurePreserving`, `pi_withDensity_prod`,
`plaq2_measurePreserving`, `ym2_map_plaq2` and `ym2SU_map_plaq2` each depend only on
`[propext, Classical.choice, Quot.sound]`.

## 9. Statement review of the abelian results (rule 2)

**`prod_plaq2_eq_wilson2` (discrete Stokes theorem).** In an abelian group G, for every field U on
the open L × T rectangle, the product of all L·T plaquette variables equals the Wilson loop around
the boundary of the rectangle (bottom row, right column, top row inverted, left column inverted).
Not weaker than intended for the full rectangle. **Narrower than the general statement:** it covers
only the loop around the whole rectangle, not an arbitrary sub-rectangle. (By shrinking L and T the
loop can be any rectangle with a corner at the origin of a smaller lattice, but that is a different
lattice, so this is a real gap.)

**`integral_char_wilson2` (exact Wilson loop).** For a compact, second countable abelian group G,
any continuous f, any real β, and any continuous homomorphism χ : G → (ℂ, ·), the Yang-Mills
expectation of χ(W) equals w^(L·T), with w = ∫ χ dν_β the single-plaquette average. For U(1) and
χ(e^{iθ}) = e^{iθ}, f = cos θ, this is the classical result E[W] = (I₁(β)/I₀(β))^Area.

What is **not** yet proved, and must not be assumed:
- (D7 and the U(1) instance have since been proved; see Sections 10 and 12);
- the identification of w with the Bessel ratio I₁(β)/I₀(β);
- the non-abelian case.

`#print axioms`: both theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## 10. Statement review of the area law (rule 2)

**`norm_integral_char_lt_one`.** If χ is a continuous homomorphism from G to the unit circle that
is not identically 1, then the single-plaquette average w = ∫ χ dν_β has |w| < 1, for every real β
and every continuous f. Proof idea: if |w| = 1, then Re(conj(w) χ) = 1 almost everywhere for ν_β;
since ν_β has a strictly positive density with respect to Haar measure, and Haar measure gives
positive mass to every non-empty open set, this forces χ ≡ 1.

**`area_law_abelian`.** Under the same hypotheses there is one number q with 0 ≤ q < 1 such that,
for every L and T, |E[χ(W_{L×T})]| = q^(L·T). That is the area law, with string tension
σ = −ln q > 0 (σ = +∞ when q = 0, which happens at β = 0).

Checks:
- *Unitarity hypothesis* `‖χ g‖ = 1`. For compact G every continuous character has this property,
  but we assume it instead of proving it. This makes the theorem slightly less general on paper,
  but not weaker for U(1), where χ is the inclusion into ℂ.
- *Nontriviality* `∃ g, χ g ≠ 1` is needed: for χ ≡ 1 the Wilson loop is identically 1.
- *Scope.* Two dimensions, free boundary, abelian G, loop around the whole rectangle. It says
  nothing about four dimensions, about non-abelian groups, or about the continuum limit.

`#print axioms`: both depend only on `[propext, Classical.choice, Quot.sound]`.

## 11. Where Prompt 2.6 stands (honest summary)

Done in one long session (9 December 2026): warm-ups W1 to W4 and the abelian 2D target D0 to D7,
all machine-checked. This was faster than the "one to two months" estimate in Section 4, mainly
because the chain lemma made the change of variables much simpler than the row-by-row plan. The
estimate for the hard targets (non-abelian 2D, strong coupling in d ≥ 3) is not changed by this:
those need new mathematics in Lean (characters of compact groups; cluster expansions), not more
of the same.

## 12. Statement review of `u1_area_law` (rule 2)

Plain English: take U(1) (Mathlib's `Circle`, the unit complex numbers) with its normalised Haar
measure, the weight exp(β Re U_p) on each plaquette, and free boundary on the L × T rectangle. For
every real β there is a number q with 0 ≤ q < 1 such that, for every L and T, the absolute value
of the expected Wilson loop around the rectangle is exactly q^(L·T).

Checks: the group, weight and observable are the standard ones for 2D compact U(1) lattice gauge
theory. The constant q is not identified with I₁(β)/I₀(β) in Lean (we know it classically, and
our Prompt 2.4 simulation agreed with it to 0.2 %). The loop is the boundary of the whole
lattice, not a small loop inside a large lattice (Section 9).

`#print axioms YangMills.u1_area_law`: `[propext, Classical.choice, Quot.sound]`.

**Audit, end of session (9 December 2026):** 29 theorems in `Audit.lean`, every one depending only
on `[propext, Classical.choice, Quot.sound]`; full `lake build` succeeds; no `sorry`, `admit` or
`axiom` in the project.
