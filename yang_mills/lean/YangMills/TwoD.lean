/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Two-dimensional lattice gauge theory with free boundary: plaquettes are independent

We work with an arbitrary compact, second countable topological group `G` and its normalised
Haar measure `μ`. The lattice is the open rectangle with vertices `(x, t)`, `0 ≤ x ≤ L`,
`0 ≤ t ≤ T` (no periodic identification).

* `H t x` is the horizontal link from `(x, t)` to `(x+1, t)`, for `t : Fin (T+1)`, `x : Fin L`;
* `V t x` is the vertical link from `(x, t)` to `(x, t+1)`, for `t : Fin T`, `x : Fin (L+1)`;
* `plaq2 (H, V) t x = H t x · V t (x+1) · (H (t+1) x)⁻¹ · (V t x)⁻¹` is the plaquette with lower
  left corner `(x, t)`.

Main results:
* `chainMap_measurePreserving` (lemma D1–D2 of `notes/plan_2_6.md`, the one-dimensional "chain"
  change of variables);
* `plaq2_measurePreserving`: under independent Haar-distributed links, the `L × T` plaquette
  variables are independent and Haar distributed.

This is the measure-theoretic heart of the exact solution of two-dimensional lattice gauge
theory (Gross and Witten, Phys. Rev. D 21 (1980) 446; Drouffe and Zuber, Phys. Rep. 102 (1983)).
-/
import YangMills.Haar
import YangMills.ProductDensity

namespace YangMills

open MeasureTheory Measure Set Function

section Chain

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

/-- The chain change of variables: from `(h₀, …, hₙ)` to
`(h₀, a₀ h₁ c₀ h₀⁻¹, …, a_{n-1} hₙ c_{n-1} h_{n-1}⁻¹)`. -/
def chainMap (n : ℕ) (a c : Fin n → G) (h : Fin (n + 1) → G) : G × (Fin n → G) :=
  (h 0, fun k => a k * h k.succ * c k * (h k.castSucc)⁻¹)

omit [CompactSpace G] in
theorem measurable_chainMap (n : ℕ) (a c : Fin n → G) : Measurable (chainMap n a c) := by
  unfold chainMap
  refine (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k => ?_)
  exact (((measurable_const.mul (measurable_pi_apply _)).mul measurable_const).mul
    (measurable_pi_apply _).inv)

omit [SecondCountableTopology G] in
/-- `y ↦ a y c b⁻¹` preserves Haar measure. -/
theorem measurePreserving_sandwich (a c b : G) :
    MeasurePreserving (fun y => a * y * c * b⁻¹) μ μ := by
  have := isMulRightInvariant_of_compact μ
  exact (measurePreserving_mul_right μ b⁻¹).comp
    ((measurePreserving_mul_right μ c).comp (measurePreserving_mul_left μ a))

/-- **The chain lemma.** If `h₀, …, hₙ` are independent and Haar distributed, so are
`h₀` and the `n` products `aₖ hₖ₊₁ cₖ hₖ⁻¹`. -/
theorem chainMap_measurePreserving :
    ∀ (n : ℕ) (a c : Fin n → G), MeasurePreserving (chainMap n a c)
      (Measure.pi fun _ => μ) (μ.prod (Measure.pi fun _ => μ))
  | 0, a, c => by
    have h1 := measurePreserving_funUnique μ (Fin 1)
    have h2 : MeasurePreserving (fun g : G => (g, (isEmptyElim : Fin 0 → G))) μ
        (μ.prod (Measure.pi fun _ : Fin 0 => μ)) := by
      refine ⟨measurable_id.prodMk measurable_const, ?_⟩
      rw [Measure.pi_of_empty, prod_dirac]
    convert h2.comp h1 using 1
    · funext h
      simp only [chainMap, comp_apply, MeasurableEquiv.funUnique_apply]
      refine Prod.ext rfl ?_
      funext k; exact k.elim0
    · rfl
  | n + 1, a, c => by
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) 0
    have ih := chainMap_measurePreserving n (a ∘ Fin.succ) (c ∘ Fin.succ)
    -- step A: apply the inductive hypothesis to the last `n + 1` variables
    have hA := (MeasurePreserving.id μ).prod ih
    -- step B: replace `y` by `a₀ y c₀ h₀⁻¹`
    have hB : MeasurePreserving
        (fun p : G × (G × (Fin n → G)) => (p.1, (a 0 * p.2.1 * c 0 * p.1⁻¹, p.2.2)))
        (μ.prod (μ.prod (Measure.pi fun _ => μ))) (μ.prod (μ.prod (Measure.pi fun _ => μ))) := by
      refine (MeasurePreserving.id μ).skew_product
        (g := fun (h0 : G) (q : G × (Fin n → G)) => (a 0 * q.1 * c 0 * h0⁻¹, q.2)) ?_ (ae_of_all _ fun h0 => ?_)
      · exact ((((measurable_const.mul (measurable_fst.comp measurable_snd)).mul
          measurable_const).mul measurable_fst.inv).prodMk (measurable_snd.comp measurable_snd))
      · exact ((measurePreserving_sandwich μ (a 0) (c 0) h0).prod
          (MeasurePreserving.id _)).map_eq
    -- step C: reassemble `(z, P')` into one vector
    have hC := (MeasurePreserving.id μ).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    convert hC.comp (hB.comp (hA.comp e)) using 1
    funext h
    simp only [comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Prod.map, id,
      Fin.insertNthEquiv]
    refine Prod.ext rfl ?_
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [chainMap, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.tail]
    · simp [chainMap, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.tail]

end Chain

section Plaquettes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

variable (G) in
/-- Gauge fields on the open `L × T` rectangle: horizontal links `H t x` and vertical links
`V t x`. -/
abbrev Field2 (L T : ℕ) : Type _ := (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G)

/-- Independent Haar-distributed links on the rectangle. -/
noncomputable def linkMeasure2 (L T : ℕ) : Measure (Field2 G L T) :=
  (Measure.pi fun _ => Measure.pi fun _ => μ).prod (Measure.pi fun _ => Measure.pi fun _ => μ)

/-- The plaquette with lower left corner `(x, t)`:
`H t x · V t (x+1) · (H (t+1) x)⁻¹ · (V t x)⁻¹`. -/
def plaq2 {L T : ℕ} (U : Field2 G L T) (t : Fin T) (x : Fin L) : G :=
  U.1 t.castSucc x * U.2 t x.succ * (U.1 t.succ x)⁻¹ * (U.2 t x.castSucc)⁻¹

/-- **Plaquettes are independent and Haar distributed** (two dimensions, free boundary,
no Boltzmann weight). If all links are independent and Haar distributed, then the `L × T`
plaquette variables are independent and Haar distributed. -/
theorem plaq2_measurePreserving (L T : ℕ) :
    MeasurePreserving (plaq2 (G := G) (L := L) (T := T)) (linkMeasure2 μ L T)
      (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L => μ) := by
  -- for fixed horizontal links, each row of vertical links is a chain
  set a : (Fin (T + 1) → Fin L → G) → Fin T → Fin L → G := fun H t x => H t.castSucc x
  set c : (Fin (T + 1) → Fin L → G) → Fin T → Fin L → G := fun H t x => (H t.succ x)⁻¹
  have hrow : ∀ H, MeasurePreserving (fun (V : Fin T → Fin (L + 1) → G) t =>
      chainMap L (a H t) (c H t) (V t)) (Measure.pi fun _ => Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ.prod (Measure.pi fun _ => μ)) := fun H =>
    measurePreserving_pi _ _ fun t => chainMap_measurePreserving μ L (a H t) (c H t)
  have hskew : MeasurePreserving
      (fun U : Field2 G L T => (U.1, fun t => chainMap L (a U.1 t) (c U.1 t) (U.2 t)))
      (linkMeasure2 μ L T) ((Measure.pi fun _ => Measure.pi fun _ => μ).prod
        (Measure.pi fun _ => μ.prod (Measure.pi fun _ => μ))) := by
    refine (MeasurePreserving.id _).skew_product
      (g := fun H (V : Fin T → Fin (L + 1) → G) t => chainMap L (a H t) (c H t) (V t)) ?_ (ae_of_all _ fun H => (hrow H).map_eq)
    refine measurable_pi_iff.mpr fun t => ?_
    simp only [chainMap, a, c]
    refine Measurable.prodMk ?_ (measurable_pi_iff.mpr fun k => ?_)
    · exact (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp measurable_snd)
    · have h1 : Measurable fun p : (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G) =>
          p.1 t.castSucc k := (measurable_pi_apply k).comp
            ((measurable_pi_apply _).comp measurable_fst)
      have h2 : Measurable fun p : (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G) =>
          p.2 t k.succ := (measurable_pi_apply _).comp ((measurable_pi_apply t).comp measurable_snd)
      have h3 : Measurable fun p : (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G) =>
          p.1 t.succ k := (measurable_pi_apply k).comp
            ((measurable_pi_apply _).comp measurable_fst)
      have h4 : Measurable fun p : (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G) =>
          p.2 t k.castSucc := (measurable_pi_apply _).comp
            ((measurable_pi_apply t).comp measurable_snd)
      exact ((h1.mul h2).mul h3.inv).mul h4.inv
  -- forget the horizontal links and the first vertical link of each row
  have hproj : MeasurePreserving
      (fun p : (Fin (T + 1) → Fin L → G) × (Fin T → G × (Fin L → G)) => fun t => (p.2 t).2)
      ((Measure.pi fun _ => Measure.pi fun _ => μ).prod
        (Measure.pi fun _ => μ.prod (Measure.pi fun _ => μ)))
      (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L => μ) :=
    (measurePreserving_pi _ _ fun _ => measurePreserving_snd).comp measurePreserving_snd
  exact hproj.comp hskew

end Plaquettes

section Weights

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

open scoped ENNReal

/-- The one-plaquette Boltzmann weight `exp(β f(g))`. -/
noncomputable def wt (β : ℝ) (f : G → ℝ) (g : G) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (β * f g))

/-- The one-plaquette distribution `z⁻¹ exp(β f(g)) dg`, with `z = ∫ exp(β f) dg`. -/
noncomputable def plaqDist (β : ℝ) (f : G → ℝ) : Measure G :=
  (∫⁻ g, wt β f g ∂μ)⁻¹ • μ.withDensity (wt β f)

/-- The Boltzmann weight of a field on the open rectangle: `∏ₚ exp(β f(Uₚ))`. -/
noncomputable def weight2 (β : ℝ) (f : G → ℝ) {L T : ℕ} (U : Field2 G L T) : ℝ≥0∞ :=
  ∏ t, ∏ x, wt β f (plaq2 U t x)

/-- The partition function on the open rectangle. -/
noncomputable def partition2 (β : ℝ) (f : G → ℝ) (L T : ℕ) : ℝ≥0∞ :=
  ∫⁻ U, weight2 β f U ∂linkMeasure2 μ L T

/-- **The two-dimensional lattice gauge theory measure with free boundary.** -/
noncomputable def ym2 (β : ℝ) (f : G → ℝ) (L T : ℕ) : Measure (Field2 G L T) :=
  (partition2 μ β f L T)⁻¹ • (linkMeasure2 μ L T).withDensity (weight2 β f)

variable {μ}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] in
theorem measurable_wt (β : ℝ) {f : G → ℝ} (hf : Continuous f) : Measurable (wt β f) :=
  (Real.continuous_exp.comp (continuous_const.mul hf)).measurable.ennreal_ofReal

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem lintegral_wt_ne_top (β : ℝ) {f : G → ℝ} (hf : Continuous f) :
    ∫⁻ g, wt β f g ∂μ ≠ ∞ := by
  have hc : Continuous fun g => Real.exp (β * f g) :=
    Real.continuous_exp.comp (continuous_const.mul hf)
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (Real.exp (β * f g₀)) ∂μ) ?_ ?_
  · simp [lintegral_const]
  · exact lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hg₀ (mem_univ g))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem lintegral_wt_ne_zero (β : ℝ) {f : G → ℝ} (hf : Continuous f) :
    ∫⁻ g, wt β f g ∂μ ≠ 0 := by
  have hc : Continuous fun g => Real.exp (β * f g) :=
    Real.continuous_exp.comp (continuous_const.mul hf)
  obtain ⟨g₁, -, hg₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  refine (lt_of_lt_of_le ?_ (lintegral_mono fun g =>
    ENNReal.ofReal_le_ofReal (hg₁ (mem_univ g)))).ne'
  simp [lintegral_const, Real.exp_pos]

/-- **Theorem D (exact solution of 2D lattice gauge theory, free boundary).** Under the
two-dimensional lattice gauge theory measure on the open `L × T` rectangle, the plaquette
variables are independent, and each has the one-plaquette law `z⁻¹ exp(β f(g)) dg`. This holds
for every real `β`, every continuous `f`, and every compact second countable group `G`. -/
theorem ym2_map_plaq2 (β : ℝ) {f : G → ℝ} (hf : Continuous f) (L T : ℕ) :
    (ym2 μ β f L T).map plaq2 = Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L =>
      plaqDist μ β f := by
  have hwt := measurable_wt (G := G) β hf
  set z := ∫⁻ g, wt β f g ∂μ with hz
  have hz0 : z ≠ 0 := lintegral_wt_ne_zero β hf
  have hzt : z ≠ ∞ := lintegral_wt_ne_top β hf
  have : IsFiniteMeasure (μ.withDensity (wt β f)) := isFiniteMeasure_withDensity hzt
  set ρ : (Fin T → Fin L → G) → ℝ≥0∞ := fun P => ∏ t, ∏ x, wt β f (P t x) with hρdef
  have hrowm : Measurable fun p : Fin L → G => ∏ x, wt β f (p x) :=
    Finset.measurable_prod _ fun x _ => hwt.comp (measurable_pi_apply x)
  have hρ : Measurable ρ :=
    Finset.measurable_prod _ fun t _ => hrowm.comp (measurable_pi_apply t)
  have hplaq := plaq2_measurePreserving μ L T
  -- the product density on plaquette configurations factorises
  have hinner : (Measure.pi fun _ : Fin L => μ).withDensity (fun p => ∏ x, wt β f (p x)) =
      Measure.pi fun _ : Fin L => μ.withDensity (wt β f) :=
    pi_withDensity_prod (fun _ => μ) (fun _ => wt β f) (fun _ => hwt) (fun _ => hzt)
  have hrowfin : ∫⁻ p, ∏ x, wt β f (p x) ∂(Measure.pi fun _ : Fin L => μ) ≠ ∞ := by
    have := congrArg (fun ν : Measure (Fin L → G) => ν univ) hinner
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this, ← Set.pi_univ, pi_pi]
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.prod_ne_top fun _ _ => hzt
  have houter : (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L => μ).withDensity ρ =
      Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L => μ.withDensity (wt β f) := by
    rw [← hinner]
    exact pi_withDensity_prod (fun _ => Measure.pi fun _ : Fin L => μ)
      (fun _ p => ∏ x, wt β f (p x)) (fun _ => hrowm) (fun _ => hrowfin)
  -- the partition function is `z ^ (L T)`
  have hZ : partition2 μ β f L T = (z ^ L) ^ T := by
    have h1 : partition2 μ β f L T = ∫⁻ P, ρ P ∂(Measure.pi fun _ : Fin T =>
        Measure.pi fun _ : Fin L => μ) := (hplaq.lintegral_comp hρ)
    have h2 := congrArg (fun ν : Measure (Fin T → Fin L → G) => ν univ) houter
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    rw [h1, h2, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  -- push the measure forward
  have hmap : (ym2 μ β f L T).map plaq2 =
      ((z ^ L) ^ T)⁻¹ • Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L =>
        μ.withDensity (wt β f) := by
    rw [ym2, Measure.map_smul, hZ]
    congr 1
    rw [show weight2 β f = ρ ∘ plaq2 from rfl, map_withDensity_comp _ hplaq.measurable hρ,
      hplaq.map_eq, houter]
    exact hplaq.measurable.aemeasurable
  -- pull the scalars out of the products
  set c : NNReal := z⁻¹.toNNReal
  have hc : (c : ℝ≥0∞) = z⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hz0)
  have hrow : Measure.pi (fun _ : Fin L => plaqDist μ β f) =
      (c ^ L : NNReal) • Measure.pi fun _ : Fin L => μ.withDensity (wt β f) := by
    have hpd : ∀ _ : Fin L, plaqDist μ β f = c • μ.withDensity (wt β f) := fun _ => by
      rw [plaqDist, ← hz, ← hc, ENNReal.smul_def]
    rw [funext hpd, pi_smul_const, Fintype.card_fin, ENNReal.smul_def, ENNReal.coe_pow]
  rw [hmap, funext fun _ : Fin T => hrow, pi_smul_const, Fintype.card_fin]
  congr 1
  push_cast
  rw [hc, ENNReal.inv_pow, ENNReal.inv_pow]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem plaqDist_isProbability (β : ℝ) {f : G → ℝ} (hf : Continuous f) :
    IsProbabilityMeasure (plaqDist μ β f) := by
  constructor
  rw [plaqDist, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (lintegral_wt_ne_zero β hf) (lintegral_wt_ne_top β hf)

/-- Theorem D for the gauge group `SU(N)` with the Wilson weight `exp(β Re tr(Uₚ)/N)`. -/
theorem ym2SU_map_plaq2 (N : ℕ) (β : ℝ) (L T : ℕ) :
    (ym2 (haarSU N) β (reTr N) L T).map plaq2 =
      Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L => plaqDist (haarSU N) β (reTr N) :=
  ym2_map_plaq2 β continuous_reTr L T

end Weights

section Abelian

/-! ### Abelian groups: discrete Stokes theorem and the exact Wilson loop -/

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Telescoping along a row: `∏ₖ g(k+1) · (∏ₖ g(k))⁻¹ = g(n) · g(0)⁻¹`. -/
theorem prod_succ_div_prod_castSucc {n : ℕ} (g : Fin (n + 1) → G) :
    (∏ k : Fin n, g k.succ) * (∏ k : Fin n, g k.castSucc)⁻¹ = g (Fin.last n) * (g 0)⁻¹ := by
  have h1 := Fin.prod_univ_succ g
  have h2 := Fin.prod_univ_castSucc g
  have e1 : ∏ k : Fin n, g k.succ = (g 0)⁻¹ * ∏ k, g k := by rw [h1]; group
  have e2 : ∏ k : Fin n, g k.castSucc = (∏ k, g k) * (g (Fin.last n))⁻¹ := by rw [h2]; group
  rw [e1, e2]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The Wilson loop around the whole `L × T` rectangle, traversed bottom, right side, top
(backwards), left side (backwards). In an abelian group the order of factors does not matter. -/
def wilson2 {L T : ℕ} (U : Field2 G L T) : G :=
  (∏ x, U.1 0 x) * (∏ t, U.2 t (Fin.last L)) * (∏ x, U.1 (Fin.last T) x)⁻¹ * (∏ t, U.2 t 0)⁻¹

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **Discrete Stokes theorem.** In an abelian group, the Wilson loop around the rectangle is
the product of all the plaquette variables inside it. -/
theorem prod_plaq2_eq_wilson2 {L T : ℕ} (U : Field2 G L T) :
    ∏ t, ∏ x, plaq2 U t x = wilson2 U := by
  have hrow : ∀ t : Fin T, ∏ x, plaq2 U t x =
      ((∏ x, U.1 t.castSucc x) * (∏ x, U.1 t.succ x)⁻¹) *
        (U.2 t (Fin.last L) * (U.2 t 0)⁻¹) := by
    intro t
    rw [← prod_succ_div_prod_castSucc (U.2 t)]
    simp only [plaq2, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  have e1 : ∏ t : Fin T, ∏ x, U.1 t.succ x =
      (∏ x, U.1 0 x)⁻¹ * ∏ s : Fin (T + 1), ∏ x, U.1 s x := by
    rw [Fin.prod_univ_succ (fun s => ∏ x, U.1 s x)]; group
  have e2 : ∏ t : Fin T, ∏ x, U.1 t.castSucc x =
      (∏ s : Fin (T + 1), ∏ x, U.1 s x) * (∏ x, U.1 (Fin.last T) x)⁻¹ := by
    rw [Fin.prod_univ_castSucc (fun s => ∏ x, U.1 s x)]; group
  simp only [hrow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [e1, e2, wilson2]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- **Exact Wilson loop in two dimensions (abelian gauge group).** For every continuous character
`χ : G → ℂ`, the expectation of `χ(W)` for the Wilson loop `W` around the `L × T` rectangle is
`w ^ (L T)`, where `w = ∫ χ dν_β` is the one-plaquette expectation. This is the exact area law. -/
theorem integral_char_wilson2 (β : ℝ) {f : G → ℝ} (hf : Continuous f) (χ : G →* ℂ)
    (hχ : Continuous χ) (L T : ℕ) :
    ∫ U, χ (wilson2 U) ∂(ym2 μ β f L T) = (∫ g, χ g ∂(plaqDist μ β f)) ^ (L * T) := by
  have := plaqDist_isProbability (μ := μ) β hf
  have hχm : Measurable χ := hχ.measurable
  have hF : Measurable fun P : Fin T → Fin L → G => ∏ t, ∏ x, χ (P t x) :=
    Finset.measurable_prod _ fun t _ => Finset.measurable_prod _ fun x _ =>
      hχm.comp ((measurable_pi_apply x).comp (measurable_pi_apply t))
  have hmeas : Measurable (plaq2 (G := G) (L := L) (T := T)) :=
    (plaq2_measurePreserving μ L T).measurable
  calc ∫ U, χ (wilson2 U) ∂(ym2 μ β f L T)
      = ∫ U, (fun P : Fin T → Fin L → G => ∏ t, ∏ x, χ (P t x)) (plaq2 U) ∂(ym2 μ β f L T) := by
        refine integral_congr_ae (ae_of_all _ fun U => ?_)
        show χ (wilson2 U) = ∏ t, ∏ x, χ (plaq2 U t x)
        rw [← prod_plaq2_eq_wilson2, map_prod]
        simp only [map_prod]
    _ = ∫ P, ∏ t, ∏ x, χ (P t x) ∂((ym2 μ β f L T).map plaq2) :=
        (integral_map hmeas.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∏ t : Fin T, ∫ p : Fin L → G, ∏ x, χ (p x) ∂(Measure.pi fun _ => plaqDist μ β f) := by
        have hD := ym2_map_plaq2 (μ := μ) β hf L T
        rw [hD]
        exact integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin T) (E := fun _ => Fin L → G)
          (fun _ p => ∏ x, χ (p x)) (μ := fun _ => Measure.pi fun _ => plaqDist μ β f)
    _ = ∏ _t : Fin T, ∏ _x : Fin L, ∫ g, χ g ∂(plaqDist μ β f) := by
        exact Finset.prod_congr rfl fun t _ =>
          integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin L) (E := fun _ => G)
            (fun _ g => χ g) (μ := fun _ => plaqDist μ β f)
    _ = _ := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, ← pow_mul]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- **Strict bound on the one-plaquette average (lemma D7).** If `χ` is a continuous unitary
character of `G` that is not identically `1`, then `‖∫ χ dν_β‖ < 1` for every real `β`. -/
theorem norm_integral_char_lt_one (β : ℝ) {f : G → ℝ} (hf : Continuous f)
    (χ : G →* ℂ) (hχ : Continuous χ) (hn : ∀ g, ‖χ g‖ = 1) (hne : ∃ g, χ g ≠ 1) :
    ‖∫ g, χ g ∂(plaqDist μ β f)‖ < 1 := by
  have := plaqDist_isProbability (μ := μ) β hf
  set ν := plaqDist μ β f with hν
  have hint : Integrable (fun g => χ g) ν :=
    hχ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set w := ∫ g, χ g ∂ν with hw
  have hle : ‖w‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
      (ae_of_all _ fun g => (hn g).le)
    simpa using this
  refine lt_of_le_of_ne hle fun heq => ?_
  set c := (starRingEnd ℂ) w with hc
  have hcn : ‖c‖ = 1 := by rw [hc, Complex.norm_conj, heq]
  have hcw : c * w = 1 := by
    rw [hc, Complex.conj_mul', heq]; simp
  -- the function `φ = 1 - Re(c χ)` is non-negative with integral zero
  set φ : G → ℝ := fun g => 1 - (c * χ g).re with hφ
  have hφc : Continuous φ :=
    continuous_const.sub (Complex.continuous_re.comp (continuous_const.mul hχ))
  have hφ0 : 0 ≤ φ := fun g => by
    have h1 : (c * χ g).re ≤ ‖c * χ g‖ := Complex.re_le_norm _
    rw [norm_mul, hcn, hn, one_mul] at h1
    simp only [Pi.zero_apply, hφ]; linarith
  have hcint : Integrable (fun g => c * χ g) ν := hint.const_mul c
  have hφint : Integrable φ ν :=
    hφc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre_int : ∫ g, (c * χ g).re ∂ν = (∫ g, c * χ g ∂ν).re := by
    have := integral_re hcint
    simpa using this
  have hreI : Integrable (fun g => (c * χ g).re) ν := hcint.re
  have hφI : ∫ g, φ g ∂ν = 0 := by
    show ∫ g, (1 - (c * χ g).re) ∂ν = 0
    rw [integral_sub (integrable_const 1) hreI, integral_const, hre_int, integral_const_mul,
      ← hw, hcw]
    simp
  have hae : φ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hφ0 hφint).mp hφI
  -- the open set where `φ > 0` is null for `ν`, hence for Haar measure, hence empty
  set S := {g | φ g ≠ 0} with hS
  have hSopen : IsOpen S := isOpen_ne_fun hφc continuous_const
  have hνS : ν S = 0 := by
    have := ae_iff.mp hae
    simpa [hS] using this
  have hμS : μ S = 0 := by
    rw [hν, plaqDist, smul_apply, smul_eq_mul, mul_eq_zero] at hνS
    rcases hνS with h | h
    · exact absurd h (ENNReal.inv_ne_zero.mpr (lintegral_wt_ne_top β hf))
    · rw [withDensity_apply_eq_zero' (measurable_wt β hf).aemeasurable] at h
      have hwt : {x | wt β f x ≠ 0} = univ := by
        ext x; simp [wt, Real.exp_pos]
      rwa [hwt, univ_inter] at h
  have hSe : S = ∅ := (hSopen.measure_eq_zero_iff μ).mp hμS
  have hall : ∀ g, c * χ g = 1 := by
    intro g
    have hg : φ g = 0 := by
      by_contra h
      have : g ∈ S := h
      rw [hSe] at this; exact this
    have hre : (c * χ g).re = 1 := by simp only [hφ] at hg; linarith
    have hnorm : ‖c * χ g‖ = 1 := by rw [norm_mul, hcn, hn, one_mul]
    apply Complex.ext
    · simpa using hre
    · have h2 := Complex.sq_norm (c * χ g)
      rw [hnorm, Complex.normSq_apply, hre] at h2
      have : (c * χ g).im * (c * χ g).im = 0 := by linarith
      simpa using mul_self_eq_zero.mp this
  have hc1 : c = 1 := by simpa using hall 1
  obtain ⟨g, hg⟩ := hne
  exact hg (by simpa [hc1] using hall g)

/-- **Area law in two dimensions (abelian gauge group, free boundary).** For a continuous
unitary character `χ` that is not identically `1`, there is a number `0 ≤ q < 1`, independent of
the lattice size, such that `‖E[χ(W)]‖ = q ^ (L T)` for the Wilson loop around every `L × T`
rectangle. Equivalently, the string tension `σ = -log q` is strictly positive (possibly `+∞`). -/
theorem area_law_abelian (β : ℝ) {f : G → ℝ} (hf : Continuous f)
    (χ : G →* ℂ) (hχ : Continuous χ) (hn : ∀ g, ‖χ g‖ = 1) (hne : ∃ g, χ g ≠ 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ L T : ℕ,
      ‖∫ U, χ (wilson2 U) ∂(ym2 μ β f L T)‖ = q ^ (L * T) :=
  ⟨‖∫ g, χ g ∂(plaqDist μ β f)‖, norm_nonneg _,
    norm_integral_char_lt_one μ β hf χ hχ hn hne,
    fun L T => by rw [integral_char_wilson2 μ β hf χ hχ L T, norm_pow]⟩

end Abelian

end YangMills
