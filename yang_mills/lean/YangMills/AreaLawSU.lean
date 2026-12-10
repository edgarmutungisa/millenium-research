/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# The area law for two-dimensional SU(N) lattice gauge theory

* `norm_integral_lt_one`: if `φ` is continuous, `‖φ‖ ≤ 1`, and no unit complex number `c` makes
  `c · φ` identically `1`, then `‖∫ φ dν_β‖ < 1` under the one-plaquette law.
* `norm_plaqMean_SU_lt_one`: for `N ≥ 2` and every real `β`, `w = E_ν[tr U] / N` has `‖w‖ < 1`.
* `area_law_SU`: hence `‖E[tr W]‖ = N · ‖w‖ ^ (T·L)` with `‖w‖ < 1`: the Wilson loop around the
  `L × T` rectangle decays exponentially in the area.
-/
import YangMills.NonAbelian2D

namespace YangMills

open MeasureTheory Measure Set Matrix Complex
open scoped ENNReal

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] in
/-- **Strict bound for a one-plaquette average.** -/
theorem norm_integral_lt_one (β : ℝ) {f : G → ℝ} (hf : Continuous f)
    (φ : G → ℂ) (hφc : Continuous φ) (hn : ∀ g, ‖φ g‖ ≤ 1)
    (hne : ∀ c : ℂ, ‖c‖ = 1 → ∃ g, c * φ g ≠ 1) :
    ‖∫ g, φ g ∂(plaqDist μ β f)‖ < 1 := by
  have := plaqDist_isProbability (μ := μ) β hf
  set ν := plaqDist μ β f with hν
  have hint : Integrable φ ν :=
    hφc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set w := ∫ g, φ g ∂ν with hw
  have hle : ‖w‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1) (ae_of_all _ hn)
    simpa using this
  refine lt_of_le_of_ne hle fun heq => ?_
  set c := (starRingEnd ℂ) w with hc
  have hcn : ‖c‖ = 1 := by rw [hc, Complex.norm_conj, heq]
  have hcw : c * w = 1 := by
    rw [hc, Complex.conj_mul', heq]; simp
  have hbound : ∀ g, ‖c * φ g‖ ≤ 1 := fun g => by
    rw [norm_mul, hcn, one_mul]; exact hn g
  set ψ : G → ℝ := fun g => 1 - (c * φ g).re with hψ
  have hψc : Continuous ψ :=
    continuous_const.sub (Complex.continuous_re.comp (continuous_const.mul hφc))
  have hψ0 : 0 ≤ ψ := fun g => by
    have h1 : (c * φ g).re ≤ ‖c * φ g‖ := Complex.re_le_norm _
    have := hbound g
    simp only [Pi.zero_apply, hψ]; linarith
  have hcint : Integrable (fun g => c * φ g) ν := hint.const_mul c
  have hψint : Integrable ψ ν :=
    hψc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre_int : ∫ g, (c * φ g).re ∂ν = (∫ g, c * φ g ∂ν).re := by
    have := integral_re hcint
    simpa using this
  have hreI : Integrable (fun g => (c * φ g).re) ν := hcint.re
  have hψI : ∫ g, ψ g ∂ν = 0 := by
    show ∫ g, (1 - (c * φ g).re) ∂ν = 0
    rw [integral_sub (integrable_const 1) hreI, integral_const, hre_int, integral_const_mul,
      ← hw, hcw]
    simp
  have hae : ψ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hψ0 hψint).mp hψI
  set S := {g | ψ g ≠ 0} with hS
  have hSopen : IsOpen S := isOpen_ne_fun hψc continuous_const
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
  obtain ⟨g, hg⟩ := hne c hcn
  apply hg
  have hψg : ψ g = 0 := by
    by_contra h
    have : g ∈ S := h
    rw [hSe] at this; exact this
  have hre : (c * φ g).re = 1 := by simp only [hψ] at hψg; linarith
  have hsq : ‖c * φ g‖ ^ 2 ≤ 1 := by
    have := hbound g
    nlinarith [norm_nonneg (c * φ g)]
  apply Complex.ext
  · simpa using hre
  · have h2 := Complex.sq_norm (c * φ g)
    rw [Complex.normSq_apply, hre] at h2
    have : (c * φ g).im * (c * φ g).im ≤ 0 := by nlinarith
    simpa using mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg _))

end General

section SUN

variable {N : ℕ}

theorem norm_trace_SU_le (U : SU N) : ‖trace (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ N := by
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    (mem_specialUnitaryGroup_iff.mp U.2).1
  calc ‖trace (U : Matrix (Fin N) (Fin N) ℂ)‖
      ≤ ∑ i, ‖(U : Matrix (Fin N) (Fin N) ℂ) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hU i i
    _ = N := by simp

theorem trace_diagIJ (a b : Fin N) (hab : a ≠ b) : trace (diagIJ a b) = N - 2 := by
  have hf : ∀ k : Fin N, (if k = a then I else 1) * (if k = b then -I else 1) =
      1 + ((if k = a then I - 1 else 0) + (if k = b then -I - 1 else 0)) := by
    intro k
    by_cases ha : k = a <;> by_cases hb : k = b
    · exact absurd (ha.symm.trans hb) hab
    all_goals simp [ha, hb, hab, Ne.symm hab] <;> ring
  rw [diagIJ, trace_diagonal]
  simp only [hf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- **The one-plaquette mean is strictly inside the unit disc** for SU(N), `N ≥ 2`, every `β`. -/
theorem norm_plaqMean_SU_lt_one (hN : 2 ≤ N) (β : ℝ) :
    ‖(∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ) ∂(plaqDist (haarSU N) β (reTr N))) / N‖ < 1 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [← integral_div]
  refine norm_integral_lt_one (haarSU N) β continuous_reTr _
    ((continuous_subtypeVal.matrix_trace).div_const _) (fun U => ?_) (fun c hc => ?_)
  · rw [norm_div, Complex.norm_natCast, div_le_one hNpos]
    exact norm_trace_SU_le U
  · by_contra hall
    simp only [not_exists, not_not] at hall
    have h1 := hall 1
    simp only [OneMemClass.coe_one, trace_one, Fintype.card_fin, div_self hN0, mul_one] at h1
    have ha : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h2 := hall ⟨diagIJ _ _, diagIJ_mem _ _ ha⟩
    simp only [h1, one_mul, trace_diagIJ _ _ ha] at h2
    rw [div_eq_one_iff_eq hN0] at h2
    have := congrArg Complex.re h2
    simp at this

/-- **Area law for 2D SU(N) lattice gauge theory** (open rectangle, Wilson action, `N ≥ 2`):
`‖E[tr W]‖ = N · q ^ (T·L)` with `q = ‖w‖ < 1`. -/
theorem area_law_SU (hN : 2 ≤ N) (β : ℝ) (L T : ℕ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ‖∫ U, trace ((wilsonNA U : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(ym2 (haarSU N) β (reTr N) L T)‖ = N * q ^ (T * L) := by
  refine ⟨_, norm_nonneg _, norm_plaqMean_SU_lt_one hN β, ?_⟩
  rw [integral_trace_wilsonNA (by omega) β L T, norm_mul, norm_pow, Complex.norm_natCast]

end SUN

end YangMills
