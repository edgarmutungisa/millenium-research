/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# A dimension-free strong-coupling expansion for SU(N) lattice gauge theory

This file works on an abstract finite lattice: a finite set `E` of links and a finite set `P`
of plaquettes, each plaquette `p` having a support `supp p ⊆ E`. Nothing depends on the
dimension, so everything here applies to the four-dimensional hypercubic lattice.

* `meanMat_haarSU_eq_zero`: for `N ≥ 2`, the Haar mean of `U ∈ SU(N)` is the zero matrix.
* `integral_obs_mul_eq_zero`: a link that occurs exactly once in a word, and on which the
  rest of the integrand does not depend, integrates the trace of the word to zero.
* `strong_coupling_bound`: with plaquette weights `1 + g_p`, `0 ≤ g_p ≤ G`,
  `‖∫ tr(W) ∏ (1 + g_p)‖ ≤ N · (∑_c q ^ |image c|) · ∫ ∏ (1 + g_p)`, `q = G / (1 + G)`,
  where `c` runs over the ways of choosing, for every link of `W`, a plaquette containing it.
-/
import YangMills.Loop
import YangMills.Word
import YangMills.Update
import YangMills.Gauge
import YangMills.AreaLawSU

namespace YangMills

open MeasureTheory Measure Set Function Matrix
open scoped ENNReal

variable {N : ℕ}

/-- **Haar mean is zero** in `SU(N)`, `N ≥ 2`: invariance under the centre element `ω · 1`. -/
theorem meanMat_haarSU_eq_zero (hN : 2 ≤ N) : meanMat (haarSU N) = 0 := by
  have hN0 : N ≠ 0 := by omega
  have hmp := haarSU_mul_left (N := N) (centreSU N hN0)
  have hω : rootOfUnity N ≠ 1 := (isPrimitiveRoot_rootOfUnity hN0).ne_one (by omega)
  ext a b
  have h1 := integral_mul_left_entry (haarSU N) (centreSU N hN0) a b
  have h2 : ∫ U, ((centreSU N hN0 * U : SU N) : Matrix (Fin N) (Fin N) ℂ) a b ∂(haarSU N) =
      meanMat (haarSU N) a b := by
    rw [meanMat, Matrix.of_apply]
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable (continuous_entry a b).aestronglyMeasurable]
  rw [h2, centreSU_coe, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul] at h1
  have : (1 - rootOfUnity N) * meanMat (haarSU N) a b = 0 := by
    rw [sub_mul, one_mul, ← h1, sub_self]
  simpa using (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω.symm)

theorem integral_trace_haar_mul_mul (hN : 2 ≤ N) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U, trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y) ∂(haarSU N) = 0 := by
  rw [integral_trace_mul_mul, meanMat_haarSU_eq_zero hN]; simp

/-- Orientation of a link in a loop: `U` or `U⁻¹`. -/
def orient {E : Type*} (o : E → Bool) (e : E) (g : SU N) : SU N := if o e then g else g⁻¹

theorem continuous_orient {E : Type*} (o : E → Bool) (e : E) :
    Continuous (orient (N := N) o e) := by
  unfold orient; split_ifs
  · exact continuous_id
  · exact continuous_inv

theorem integral_trace_orient (hN : 2 ≤ N) {E : Type*} (o : E → Bool) (e : E)
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∫ u, trace (X * ((orient o e u : SU N) : Matrix (Fin N) (Fin N) ℂ) * Y) ∂(haarSU N) = 0 := by
  unfold orient
  split_ifs
  · exact integral_trace_haar_mul_mul hN X Y
  · have hmp := haarSU_inv (N := N)
    have hc : Continuous fun u : SU N => trace (X * (u : Matrix (Fin N) (Fin N) ℂ) * Y) :=
      ((continuous_const.matrix_mul continuous_subtypeVal).matrix_mul continuous_const).matrix_trace
    rw [← integral_trace_haar_mul_mul hN X Y]
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]

section Abstract

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The observable: the trace of a word with `SU(N)` constants whose variables are links,
each with an orientation. -/
noncomputable def obs (ℓ : List (SU N ⊕ E)) (o : E → Bool) (U : E → SU N) : ℂ :=
  trace ((evalG ℓ fun e => orient o e (U e) : SU N) : Matrix (Fin N) (Fin N) ℂ)

theorem continuous_obs (ℓ : List (SU N ⊕ E)) (o : E → Bool) : Continuous (obs ℓ o) := by
  have h : ∀ U : E → SU N, obs ℓ o U =
      trace (evalW (toMatW ℓ) fun e => ((orient o e (U e) : SU N) : Matrix (Fin N) (Fin N) ℂ)) :=
    fun U => by rw [obs, evalW_toMatW]
  simp only [funext h]
  exact (continuous_evalW _).comp (continuous_pi fun e => continuous_subtypeVal.comp
    ((continuous_orient o e).comp (continuous_apply e))) |>.matrix_trace

theorem norm_obs_le (ℓ : List (SU N ⊕ E)) (o : E → Bool) (U : E → SU N) : ‖obs ℓ o U‖ ≤ N :=
  norm_trace_SU_le _

omit [DecidableEq E] in
theorem integrable_of_continuous_pi {F : (E → SU N) → ℂ} (hF : Continuous F) :
    Integrable F (Measure.pi fun _ : E => haarSU N) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **One-link vanishing.** If the link `e` occurs once in the word and `F` does not depend
on `U e`, then `∫ tr(W) · F = 0` under the product Haar measure. -/
theorem integral_obs_mul_eq_zero (hN : 2 ≤ N) (ℓ : List (SU N ⊕ E)) (hnd : (varsG ℓ).Nodup)
    (o : E → Bool) (e : E) (he : e ∈ varsG ℓ) {F : (E → SU N) → ℂ} (hF : Continuous F)
    (hFe : ∀ U u, F (update U e u) = F U) :
    ∫ U, obs ℓ o U * F U ∂(Measure.pi fun _ : E => haarSU N) = 0 := by
  have hint : Integrable (fun U => obs ℓ o U * F U) (Measure.pi fun _ : E => haarSU N) :=
    integrable_of_continuous_pi ((continuous_obs ℓ o).mul hF)
  rw [integral_eq_integral_update (haarSU N) e hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun P => ?_)
  simp only [Pi.zero_apply]
  set M : E → Matrix (Fin N) (Fin N) ℂ := fun e' => ((orient o e' (P e') : SU N) :
    Matrix (Fin N) (Fin N) ℂ)
  obtain ⟨X, Y, hXY⟩ := evalW_update_split (toMatW ℓ) M e
    (by rw [varsW_toMatW]; exact hnd) (by rw [varsW_toMatW]; exact he)
  have hupd : ∀ u : SU N, obs ℓ o (update P e u) =
      trace (X * ((orient o e u : SU N) : Matrix (Fin N) (Fin N) ℂ) * Y) := by
    intro u
    rw [obs, ← evalW_toMatW, ← hXY]
    congr 1; congr 1
    funext e'
    by_cases h : e' = e
    · subst h; simp
    · simp [h, M]
  simp only [hupd, hFe]
  rw [integral_mul_const, integral_trace_orient hN, zero_mul]

end Abstract

section Expansion

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- `∑_{S ⊇ Γ} ∏_{p ∈ S} x p = ∏_p (x p if p ∈ Γ, else 1 + x p)`. -/
theorem sum_supset_prod (Γ : Finset P) (x : P → ℝ) :
    ∑ S ∈ (Finset.univ : Finset P).powerset.filter (Γ ⊆ ·), ∏ p ∈ S, x p =
      ∏ p, (if p ∈ Γ then x p else 1 + x p) := by
  have h1 : ∀ p, (if p ∈ Γ then x p else 1 + x p) = x p + (if p ∈ Γ then 0 else 1) := by
    intro p; split_ifs <;> ring
  simp only [h1]
  rw [Finset.prod_add, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hΓ : Γ ⊆ t
  · have h2 : ∏ i ∈ Finset.univ \ t, (if i ∈ Γ then (0 : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have : p ∉ Γ := fun h => (Finset.mem_sdiff.mp hp).2 (hΓ h)
      simp [this]
    rw [h2, mul_one, ite_cond_eq_true _ _ (eq_true hΓ)]
  · rw [ite_cond_eq_false _ _ (eq_false hΓ)]
    obtain ⟨p, hpΓ, hpt⟩ := Finset.not_subset.mp hΓ
    rw [Finset.prod_eq_zero (i := p) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpt⟩)
      (by simp [hpΓ]), mul_zero]

/-- Pointwise: `∏_p (x p if p ∈ Γ, else 1 + x p) ≤ q ^ |Γ| ∏_p (1 + x p)`, `q = G / (1 + G)`. -/
theorem prod_ite_le (Γ : Finset P) (x : P → ℝ) {G : ℝ} (hG : 0 ≤ G) (hx0 : ∀ p, 0 ≤ x p)
    (hxG : ∀ p, x p ≤ G) :
    ∏ p, (if p ∈ Γ then x p else 1 + x p) ≤ (G / (1 + G)) ^ Γ.card * ∏ p, (1 + x p) := by
  calc ∏ p, (if p ∈ Γ then x p else 1 + x p)
      ≤ ∏ p, ((if p ∈ Γ then G / (1 + G) else 1) * (1 + x p)) := by
        refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p _ => ?_)
        · split_ifs <;> linarith [hx0 p]
        · split_ifs with h
          · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
            nlinarith [hxG p, hx0 p]
          · simp
    _ = (G / (1 + G)) ^ Γ.card * ∏ p, (1 + x p) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- For every link of `A`, a plaquette containing it. -/
noncomputable def choices (supp : P → Finset E) (A : Finset E) : Finset (A → P) :=
  Finset.univ.filter fun c => ∀ e : A, (e : E) ∈ supp (c e)

/-- **Strong-coupling bound (abstract lattice, any dimension).** Let the plaquette weights be
`1 + g_p` with `0 ≤ g_p ≤ G`, each `g_p` depending only on the links in `supp p`. Let `W` be a
word with `SU(N)` constants in which every link occurs at most once, and `N ≥ 2`. Then
`‖∫ tr(W) ∏_p (1 + g_p)‖ ≤ N · (∑_c q ^ |image c|) · ∫ ∏_p (1 + g_p)` with `q = G / (1 + G)`,
where `c` runs over the ways of choosing, for every link of `W`, a plaquette containing it. -/
theorem strong_coupling_bound (hN : 2 ≤ N) (ℓ : List (SU N ⊕ E)) (hnd : (varsG ℓ).Nodup)
    (o : E → Bool) (supp : P → Finset E) (g : P → (E → SU N) → ℝ)
    (hgc : ∀ p, Continuous (g p)) {G : ℝ} (hG : 0 ≤ G) (hg0 : ∀ p U, 0 ≤ g p U)
    (hgG : ∀ p U, g p U ≤ G) (hloc : ∀ p U e u, e ∉ supp p → g p (update U e u) = g p U) :
    ‖∫ U, obs ℓ o U * ((∏ p, (1 + g p U) : ℝ) : ℂ) ∂(Measure.pi fun _ : E => haarSU N)‖ ≤
      N * (∑ c ∈ choices supp (varsG ℓ).toFinset, (G / (1 + G)) ^ (Finset.univ.image c).card) *
        ∫ U, ∏ p, (1 + g p U) ∂(Measure.pi fun _ : E => haarSU N) := by
  classical
  set μE := Measure.pi fun _ : E => haarSU N with hμE
  set A := (varsG ℓ).toFinset with hA
  set q := G / (1 + G) with hq
  set gS : Finset P → (E → SU N) → ℝ := fun S U => ∏ p ∈ S, g p U with hgS
  have hgSc : ∀ S, Continuous (gS S) := fun S => continuous_finsetProd _ fun p _ => hgc p
  have hgS0 : ∀ S U, 0 ≤ gS S U := fun S U => Finset.prod_nonneg fun p _ => hg0 p U
  have hreal : ∀ {F : (E → SU N) → ℝ}, Continuous F → Integrable F μE := fun hF =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set cov : Finset P → Prop := fun S => ∀ e ∈ A, ∃ p ∈ S, e ∈ supp p with hcov
  -- expand the product
  have hexp : ∀ U, ((∏ p, (1 + g p U) : ℝ) : ℂ) =
      ∑ S ∈ (Finset.univ : Finset P).powerset, ((gS S U : ℝ) : ℂ) := fun U => by
    rw [Finset.prod_one_add, Complex.ofReal_sum]
  have hstep1 : ∫ U, obs ℓ o U * ((∏ p, (1 + g p U) : ℝ) : ℂ) ∂μE =
      ∑ S ∈ (Finset.univ : Finset P).powerset, ∫ U, obs ℓ o U * ((gS S U : ℝ) : ℂ) ∂μE := by
    simp only [hexp, Finset.mul_sum]
    exact integral_finsetSum _ fun S _ => integrable_of_continuous_pi
      ((continuous_obs ℓ o).mul (Complex.continuous_ofReal.comp (hgSc S)))
  -- each term: zero unless covering, else bounded by `N ∫ gS`
  have hterm : ∀ S, ‖∫ U, obs ℓ o U * ((gS S U : ℝ) : ℂ) ∂μE‖ ≤
      if cov S then N * ∫ U, gS S U ∂μE else 0 := by
    intro S
    by_cases hS : cov S
    · rw [if_pos hS, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hreal (continuous_const.mul (hgSc S)))
        (ae_of_all _ fun U => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hgS0 S U)]
      exact mul_le_mul_of_nonneg_right (norm_obs_le ℓ o U) (hgS0 S U)
    · rw [if_neg hS]
      simp only [hcov, not_forall, not_exists, not_and] at hS
      obtain ⟨e, heA, he⟩ := hS
      rw [integral_obs_mul_eq_zero hN ℓ hnd o e (List.mem_toFinset.mp heA)
        (F := fun U => ((gS S U : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (hgSc S))
        (fun U u => ?_)]
      · simp
      · simp only [hgS]
        congr 1
        exact Finset.prod_congr rfl fun p hp => hloc p U e u (he p hp)
  -- pointwise combinatorics
  have hpt : ∀ U, (∑ S ∈ (Finset.univ : Finset P).powerset, if cov S then gS S U else 0) ≤
      (∑ c ∈ choices supp A, q ^ (Finset.univ.image c).card) * ∏ p, (1 + g p U) := by
    intro U
    calc (∑ S ∈ (Finset.univ : Finset P).powerset, if cov S then gS S U else 0)
        ≤ ∑ S ∈ (Finset.univ : Finset P).powerset, ∑ c ∈ choices supp A,
            if Finset.univ.image c ⊆ S then gS S U else 0 := by
          refine Finset.sum_le_sum fun S _ => ?_
          split_ifs with hS
          · choose f hf using fun e : A => hS e e.2
            have hfc : f ∈ choices supp A := by
              simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun e => (hf e).2
            have hfS : Finset.univ.image f ⊆ S := by
              intro p hp
              obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hp
              exact (hf e).1
            calc gS S U = if Finset.univ.image f ⊆ S then gS S U else 0 := by rw [if_pos hfS]
              _ ≤ _ := Finset.single_le_sum (f := fun c => if Finset.univ.image c ⊆ S then
                    gS S U else 0) (fun c _ => by split_ifs <;> simp [hgS0]) hfc
          · exact Finset.sum_nonneg fun c _ => by split_ifs <;> simp [hgS0]
      _ = ∑ c ∈ choices supp A, ∑ S ∈ (Finset.univ : Finset P).powerset.filter
            (Finset.univ.image c ⊆ ·), gS S U := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ c ∈ choices supp A, ∏ p, (if p ∈ Finset.univ.image c then g p U else 1 + g p U) :=
          Finset.sum_congr rfl fun c _ => sum_supset_prod _ _
      _ ≤ ∑ c ∈ choices supp A, q ^ (Finset.univ.image c).card * ∏ p, (1 + g p U) :=
          Finset.sum_le_sum fun c _ => prod_ite_le _ _ hG (fun p => hg0 p U) (fun p => hgG p U)
      _ = _ := by rw [Finset.sum_mul]
  -- assemble
  have hwc : Continuous fun U => ∏ p, (1 + g p U) :=
    continuous_finsetProd _ fun p _ => continuous_const.add (hgc p)
  have hHc : Continuous fun U =>
      ∑ S ∈ (Finset.univ : Finset P).powerset, if cov S then gS S U else 0 :=
    continuous_finsetSum _ fun S _ => by split_ifs; exacts [hgSc S, continuous_const]
  calc ‖∫ U, obs ℓ o U * ((∏ p, (1 + g p U) : ℝ) : ℂ) ∂μE‖
      ≤ ∑ S ∈ (Finset.univ : Finset P).powerset, ‖∫ U, obs ℓ o U * ((gS S U : ℝ) : ℂ) ∂μE‖ := by
        rw [hstep1]; exact norm_sum_le _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset P).powerset, if cov S then N * ∫ U, gS S U ∂μE else 0 :=
        Finset.sum_le_sum fun S _ => hterm S
    _ = N * ∫ U, (∑ S ∈ (Finset.univ : Finset P).powerset,
          if cov S then gS S U else 0) ∂μE := by
        rw [integral_finsetSum _ fun S _ => by
          split_ifs; exacts [hreal (hgSc S), integrable_zero _ _ _]]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs <;> simp
    _ ≤ N * ∫ U, (∑ c ∈ choices supp A, q ^ (Finset.univ.image c).card) *
          ∏ p, (1 + g p U) ∂μE := by
        have hc2 : Continuous fun U => (∑ c ∈ choices supp A, q ^ (Finset.univ.image c).card) *
            ∏ p, (1 + g p U) := continuous_const.mul hwc
        exact mul_le_mul_of_nonneg_left (integral_mono (hreal hHc) (hreal hc2) hpt)
          (Nat.cast_nonneg _)
    _ = _ := by rw [integral_const_mul, mul_assoc]

omit [Fintype E] in
/-- **Counting.** If every link of `A` lies in at most `K` plaquettes and every plaquette has at
most `m` links, then `∑_c q ^ |image c| ≤ K ^ |A| · q ^ (|A| / m)` for `0 ≤ q ≤ 1`. -/
theorem sum_choices_le (supp : P → Finset E) (A : Finset E) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {K m : ℕ} (hK : ∀ e ∈ A, (Finset.univ.filter fun p => e ∈ supp p).card ≤ K)
    (hm : ∀ p, (supp p).card ≤ m) :
    ∑ c ∈ choices supp A, q ^ (Finset.univ.image c).card ≤ K ^ A.card * q ^ (A.card / m) := by
  classical
  have hterm : ∀ c ∈ choices supp A, q ^ (Finset.univ.image c).card ≤ q ^ (A.card / m) := by
    intro c hc
    simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine pow_le_pow_of_le_one hq0 hq1 (Nat.div_le_of_le_mul ?_)
    have hsub : A ⊆ (Finset.univ.image c).biUnion supp := by
      intro e he
      exact Finset.mem_biUnion.mpr ⟨c ⟨e, he⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hc ⟨e, he⟩⟩
    calc A.card ≤ ((Finset.univ.image c).biUnion supp).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Finset.univ.image c, (supp p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Finset.univ.image c, m := Finset.sum_le_sum fun p _ => hm p
      _ = m * (Finset.univ.image c).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : (choices supp A).card ≤ K ^ A.card := by
    have hsub : choices supp A ⊆
        Fintype.piFinset fun e : A => Finset.univ.filter fun p => (e : E) ∈ supp p := by
      intro c hc
      simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
    calc (choices supp A).card ≤ _ := Finset.card_le_card hsub
      _ = ∏ e : A, (Finset.univ.filter fun p => (e : E) ∈ supp p).card := Fintype.card_piFinset _
      _ ≤ ∏ _e : A, K := Finset.prod_le_prod' fun e _ => hK e e.2
      _ = K ^ A.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  calc ∑ c ∈ choices supp A, q ^ (Finset.univ.image c).card
      ≤ ∑ _c ∈ choices supp A, q ^ (A.card / m) := Finset.sum_le_sum hterm
    _ = (choices supp A).card * q ^ (A.card / m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K ^ A.card * q ^ (A.card / m) := by
        gcongr
        exact_mod_cast hcard

end Expansion

end YangMills
