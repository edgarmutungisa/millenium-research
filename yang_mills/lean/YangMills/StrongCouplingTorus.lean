/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Strong-coupling Wilson-loop bound on the d-dimensional periodic lattice (d = 4 included)

For the SU(N) lattice Yang-Mills measure on the periodic lattice `(ℤ/L)^d`, `N ≥ 2`, every real
`β`, and every Wilson loop `W` in which each link occurs at most once, with `|W|` links,

  `‖E[tr W]‖ ≤ N · (2(d-1)) ^ |W| · q ^ (|W| / 4)`,  `q = 1 - exp(-2|β|)`.

For `d = 4` this is `N · 6 ^ |W| · q ^ (|W| / 4)`, which decays exponentially in the length of
the loop once `6⁴ q < 1`.
-/
import YangMills.StrongCoupling

namespace YangMills

open MeasureTheory Measure Set Function Matrix Finset
open scoped ENNReal

variable {d L N : ℕ} [NeZero L]

/-- Plaquette labels `(x, μ, ν)`; only `μ < ν` carry a weight. -/
abbrev PlaqIdx (d L : ℕ) := Site d L × Fin d × Fin d

/-- A gauge field from a function on links. -/
def curryF (U : Site d L × Fin d → SU N) : GaugeField d L (SU N) := fun x μ => U (x, μ)

/-- The four links of the plaquette `(x, μ, ν)`, `μ < ν`. -/
def plaqSupp (q : PlaqIdx d L) : Finset (Site d L × Fin d) :=
  if q.2.1 < q.2.2 then
    {(q.1, q.2.1), (q.1.step q.2.1, q.2.2), (q.1.step q.2.2, q.2.1), (q.1, q.2.2)}
  else ∅

/-- `exp(β Re tr U_p / N) = exp(-|β|) (1 + gW p)`. -/
noncomputable def gW (β : ℝ) (q : PlaqIdx d L) (U : Site d L × Fin d → SU N) : ℝ :=
  if q.2.1 < q.2.2 then
    Real.exp (β * reTr N (plaquette (curryF U) q.1 q.2.1 q.2.2) + |β|) - 1
  else 0

theorem continuous_curryF : Continuous (curryF (d := d) (L := L) (N := N)) :=
  continuous_pi fun x => continuous_pi fun μ => continuous_apply (x, μ)

theorem continuous_gW (β : ℝ) (q : PlaqIdx d L) : Continuous (gW (N := N) β q) := by
  unfold gW
  split_ifs
  · exact ((continuous_const.mul (continuous_reTr.comp
      ((continuous_plaquette _ _ _).comp continuous_curryF))).add continuous_const).rexp.sub
      continuous_const
  · exact continuous_const

theorem exponent_bounds (β : ℝ) (U : SU N) :
    0 ≤ β * reTr N U + |β| ∧ β * reTr N U + |β| ≤ 2 * |β| := by
  have h := abs_reTr_le_one U
  have h1 : |β * reTr N U| ≤ |β| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
  have := abs_le.mp h1
  constructor <;> linarith [this.1, this.2]

theorem gW_nonneg (β : ℝ) (q : PlaqIdx d L) (U : Site d L × Fin d → SU N) : 0 ≤ gW β q U := by
  unfold gW; split_ifs
  · linarith [Real.one_le_exp (exponent_bounds (N := N) β
      (plaquette (curryF U) q.1 q.2.1 q.2.2)).1]
  · rfl

theorem gW_le (β : ℝ) (q : PlaqIdx d L) (U : Site d L × Fin d → SU N) :
    gW β q U ≤ Real.exp (2 * |β|) - 1 := by
  unfold gW; split_ifs
  · linarith [Real.exp_le_exp.mpr (exponent_bounds (N := N) β
      (plaquette (curryF U) q.1 q.2.1 q.2.2)).2]
  · linarith [Real.one_le_exp (show 0 ≤ 2 * |β| by positivity)]

theorem gW_local (β : ℝ) (q : PlaqIdx d L) (U : Site d L × Fin d → SU N) (e : Site d L × Fin d)
    (u : SU N) (he : e ∉ plaqSupp q) : gW β q (update U e u) = gW β q U := by
  unfold gW plaqSupp at *
  split_ifs at * with h
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have hp : plaquette (curryF (update U e u)) q.1 q.2.1 q.2.2 =
        plaquette (curryF U) q.1 q.2.1 q.2.2 := by
      simp only [plaquette, curryF, update_of_ne (Ne.symm he.1), update_of_ne (Ne.symm he.2.1),
        update_of_ne (Ne.symm he.2.2.1), update_of_ne (Ne.symm he.2.2.2)]
    rw [hp]
  · rfl

theorem card_plaqSupp_le (q : PlaqIdx d L) : (plaqSupp q).card ≤ 4 := by
  unfold plaqSupp; split_ifs
  · exact Finset.card_le_four
  · simp

/-- Every link lies in at most `2(d-1)` plaquettes. -/
theorem card_plaq_containing_le (e : Site d L × Fin d) :
    (Finset.univ.filter fun q : PlaqIdx d L => e ∈ plaqSupp q).card ≤ 2 * (d - 1) := by
  obtain ⟨y, α⟩ := e
  let cand : Fin d × Bool → PlaqIdx d L := fun p =>
    (if p.2 then y else y - unitVec p.1, min α p.1, max α p.1)
  have hsub : Finset.univ.filter (fun q : PlaqIdx d L => (y, α) ∈ plaqSupp q) ⊆
      ((Finset.univ.filter (· ≠ α)) ×ˢ (Finset.univ : Finset Bool)).image cand := by
    rintro ⟨x, μ, ν⟩ hq
    have hq' : (y, α) ∈ plaqSupp ((x, μ, ν) : PlaqIdx d L) := (Finset.mem_filter.mp hq).2
    unfold plaqSupp at hq'
    dsimp only at hq'
    split_ifs at hq' with hμν
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq'
      have hq := hq'
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, cand, Prod.exists, Prod.mk.injEq]
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ν, true, ⟨hμν.ne', trivial⟩, by simp [min_eq_left hμν.le, max_eq_right hμν.le]⟩
      · exact ⟨μ, false, ⟨hμν.ne, trivial⟩, by simp [Site.step, min_eq_right hμν.le, max_eq_left hμν.le]⟩
      · exact ⟨ν, false, ⟨hμν.ne', trivial⟩, by simp [Site.step, min_eq_left hμν.le, max_eq_right hμν.le]⟩
      · exact ⟨μ, true, ⟨hμν.ne, trivial⟩, by simp [min_eq_right hμν.le, max_eq_left hμν.le]⟩
    · simp at hq'
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter (· ≠ α)) ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 2 * (d - 1) := by
        rw [Finset.card_product, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [mul_comm]

/-- The Boltzmann factor factorises: `exp(-S) = exp(-(β + |β|) n) ∏_q (1 + gW q)`. -/
theorem exp_neg_action_eq (β : ℝ) (U : Site d L × Fin d → SU N) :
    Real.exp (-wilsonActionSU N β (curryF U)) =
      Real.exp (-(β + |β|) * numPlaquettes d L) * ∏ q : PlaqIdx d L, (1 + gW β q U) := by
  have h1 : ∀ q : PlaqIdx d L, 1 + gW β q U = if q.2.1 < q.2.2 then
      Real.exp (β * reTr N (plaquette (curryF U) q.1 q.2.1 q.2.2) + |β|) else 1 := by
    intro q; unfold gW; split_ifs <;> ring
  simp only [h1]
  rw [Fintype.prod_prod_type]
  have h2 : ∀ x : Site d L, (∏ p : Fin d × Fin d, if p.1 < p.2 then
      Real.exp (β * reTr N (plaquette (curryF U) x p.1 p.2) + |β|) else 1) =
      ∏ p ∈ planes d, Real.exp (β * reTr N (plaquette (curryF U) x p.1 p.2) + |β|) := by
    intro x; rw [← Finset.prod_filter]; rfl
  simp only [h2, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [wilsonActionSU, wilsonAction, numPlaquettes, Finset.mul_sum, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- Expectations under the lattice Yang-Mills measure as a ratio of integrals. -/
theorem integral_yangMills_eq (β : ℝ) {F : GaugeField d L (SU N) → ℂ} (hF : Continuous F) :
    ∫ V, F V ∂(yangMillsMeasure d L N β) =
      (∫ V, ((Real.exp (-wilsonActionSU N β V) : ℝ) : ℂ) * F V ∂(linkMeasure d L N)) /
        ((∫ V, Real.exp (-wilsonActionSU N β V) ∂(linkMeasure d L N) : ℝ) : ℂ) := by
  set ρ : GaugeField d L (SU N) → ℝ := fun V => Real.exp (-wilsonActionSU N β V) with hρ
  have hρc : Continuous ρ := (continuous_wilsonActionSU β).neg.rexp
  have hint : Integrable ρ (linkMeasure d L N) :=
    hρc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : partitionFunction d L N β = ENNReal.ofReal (∫ V, ρ V ∂(linkMeasure d L N)) := by
    rw [partitionFunction]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun V => (Real.exp_pos _).le)).symm
  have hbm : Measurable (boltzmann d L N β) :=
    ENNReal.measurable_ofReal.comp hρc.measurable
  rw [yangMillsMeasure, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hbm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    hZ, ENNReal.toReal_inv, ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  simp only [boltzmann, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  rw [div_eq_inv_mul, Complex.ofReal_inv]

/-- **Strong-coupling bound for Wilson loops on the d-dimensional periodic lattice.**
For `N ≥ 2`, every real `β` and every word `W` in which each link occurs at most once,
`‖E[tr W]‖ ≤ N (2(d-1))^|W| (1 - exp(-2|β|))^(|W|/4)`, where `|W|` is the number of links. -/
theorem wilson_loop_strong_coupling (hN : 2 ≤ N) (β : ℝ)
    (ℓ : List (SU N ⊕ (Site d L × Fin d))) (hnd : (varsG ℓ).Nodup)
    (o : Site d L × Fin d → Bool) :
    ‖∫ V, obs ℓ o (fun e => V e.1 e.2) ∂(yangMillsMeasure d L N β)‖ ≤
      N * ((2 * (d - 1) : ℕ) : ℝ) ^ (varsG ℓ).toFinset.card *
        (1 - Real.exp (-2 * |β|)) ^ ((varsG ℓ).toFinset.card / 4) := by
  set A := (varsG ℓ).toFinset with hA
  set n := (varsG ℓ).toFinset.card
  set μE := Measure.pi fun _ : Site d L × Fin d => haarSU N with hμE
  set w : (Site d L × Fin d → SU N) → ℝ := fun U => ∏ q : PlaqIdx d L, (1 + gW β q U) with hw
  set C := Real.exp (-(β + |β|) * numPlaquettes d L) with hC
  have hCpos : 0 < C := Real.exp_pos _
  have hobsc : Continuous fun V : GaugeField d L (SU N) => obs ℓ o (fun e => V e.1 e.2) :=
    (continuous_obs ℓ o).comp (continuous_pi fun e =>
      (continuous_apply e.2).comp (continuous_apply e.1))
  rw [integral_yangMills_eq β hobsc]
  have hcur := measurePreserving_curry_pi (ι := Site d L) (κ := Fin d) (haarSU N)
  have hnum : ∫ V, ((Real.exp (-wilsonActionSU N β V) : ℝ) : ℂ) * obs ℓ o (fun e => V e.1 e.2)
      ∂(linkMeasure d L N) = (C : ℂ) * ∫ U, obs ℓ o U * ((w U : ℝ) : ℂ) ∂μE := by
    rw [linkMeasure, ← hcur.integral_comp' (fun V : GaugeField d L (SU N) =>
      ((Real.exp (-wilsonActionSU N β V) : ℝ) : ℂ) * obs ℓ o (fun e => V e.1 e.2)),
      ← integral_const_mul]
    congr 1; funext U
    show ((Real.exp (-wilsonActionSU N β (curryF U)) : ℝ) : ℂ) * obs ℓ o U = _
    rw [exp_neg_action_eq, Complex.ofReal_mul]
    simp only [hw, hC]
    ring
  have hden : ∫ V, Real.exp (-wilsonActionSU N β V) ∂(linkMeasure d L N) = C * ∫ U, w U ∂μE := by
    rw [linkMeasure, ← hcur.integral_comp' (fun V : GaugeField d L (SU N) =>
      Real.exp (-wilsonActionSU N β V)), ← integral_const_mul]
    congr 1; funext U
    exact exp_neg_action_eq β U
  have hw1 : ∀ U, 1 ≤ w U := fun U => by
    calc (1 : ℝ) = ∏ _q : PlaqIdx d L, (1 : ℝ) := by simp
      _ ≤ w U := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun q _ => by linarith [gW_nonneg β q U])
  have hwc : Continuous w := continuous_finsetProd _ fun q _ =>
    continuous_const.add (continuous_gW β q)
  have hJ : 1 ≤ ∫ U, w U ∂μE := by
    calc (1 : ℝ) = ∫ _U, (1 : ℝ) ∂μE := by simp
      _ ≤ ∫ U, w U ∂μE := integral_mono (integrable_const 1)
          (hwc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hw1
  have hJpos : 0 < ∫ U, w U ∂μE := by linarith
  -- the abstract bound
  have hG : 0 ≤ Real.exp (2 * |β|) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * |β| by positivity)]
  have hbound := strong_coupling_bound hN ℓ hnd o plaqSupp (gW β) (continuous_gW β) hG
    (gW_nonneg β) (gW_le β) (gW_local β)
  have hq : (Real.exp (2 * |β|) - 1) / (1 + (Real.exp (2 * |β|) - 1)) =
      1 - Real.exp (-2 * |β|) := by
    rw [add_sub_cancel, sub_div, div_self (Real.exp_pos _).ne', neg_mul, Real.exp_neg, one_div]
  rw [hq] at hbound
  have hq0 : 0 ≤ 1 - Real.exp (-2 * |β|) := by
    have : Real.exp (-2 * |β|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg β])
    linarith
  have hq1 : 1 - Real.exp (-2 * |β|) ≤ 1 := by linarith [Real.exp_pos (-2 * |β|)]
  have hsum := sum_choices_le plaqSupp A hq0 hq1 (K := 2 * (d - 1)) (m := 4)
    (fun e _ => card_plaq_containing_le e) card_plaqSupp_le
  rw [hnum, hden, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hCpos.le, Real.norm_of_nonneg (mul_pos hCpos hJpos).le,
    mul_div_mul_left _ _ hCpos.ne', div_le_iff₀ hJpos]
  calc ‖∫ U, obs ℓ o U * ((w U : ℝ) : ℂ) ∂μE‖
      ≤ N * (∑ c ∈ choices plaqSupp A, (1 - Real.exp (-2 * |β|)) ^ (Finset.univ.image c).card) *
          ∫ U, w U ∂μE := hbound
    _ ≤ N * (((2 * (d - 1) : ℕ) : ℝ) ^ A.card * (1 - Real.exp (-2 * |β|)) ^ (A.card / 4)) *
          ∫ U, w U ∂μE := by
        gcongr
    _ = _ := by ring

/-- **Four dimensions.** On the 4D periodic lattice, `‖E[tr W]‖ ≤ N · 6^|W| · q^(|W|/4)` with
`q = 1 - exp(-2|β|)`, for every SU(N) (`N ≥ 2`), every `β` and every loop using each link once. -/
theorem wilson_loop_strong_coupling_4D (hN : 2 ≤ N) (β : ℝ)
    (ℓ : List (SU N ⊕ (Site 4 L × Fin 4))) (hnd : (varsG ℓ).Nodup) (o : Site 4 L × Fin 4 → Bool) :
    ‖∫ V, obs ℓ o (fun e => V e.1 e.2) ∂(yangMillsMeasure 4 L N β)‖ ≤
      N * 6 ^ (varsG ℓ).toFinset.card *
        (1 - Real.exp (-2 * |β|)) ^ ((varsG ℓ).toFinset.card / 4) := by
  have h := wilson_loop_strong_coupling (d := 4) hN β ℓ hnd o
  convert h using 3

end YangMills
