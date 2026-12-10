/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# The mean of a conjugation-invariant random SU(N) matrix is a scalar

If the law `ν` of a random matrix `U ∈ SU(N)` is unchanged by every conjugation `U ↦ h U h⁻¹`,
then the entrywise mean `E[U]` commutes with all of `SU(N)`, hence (by `Commutant.lean`)

  `E[U] = (E[tr U] / N) · 1`.

The one-plaquette law of two-dimensional SU(N) lattice gauge theory is conjugation invariant,
because Haar measure is two-sided invariant and `Re tr` is a class function.
-/
import YangMills.Commutant
import YangMills.Gauge
import YangMills.TwoD

namespace YangMills

open MeasureTheory Measure Matrix
open scoped ENNReal

variable {N : ℕ}

/-- The entrywise mean of a random `SU(N)` matrix. -/
noncomputable def meanMat (ν : Measure (SU N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => ∫ U, (U : Matrix (Fin N) (Fin N) ℂ) a b ∂ν

theorem integrable_of_continuous_SU (ν : Measure (SU N)) [IsFiniteMeasure ν] {F : SU N → ℂ}
    (hF : Continuous F) : Integrable F ν :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_entry (a b : Fin N) :
    Continuous fun U : SU N => (U : Matrix (Fin N) (Fin N) ℂ) a b :=
  (continuous_subtypeVal).matrix_elem a b

/-- `∫ (h U)ₐᵦ = (h · E[U])ₐᵦ`. -/
theorem integral_mul_left_entry (ν : Measure (SU N)) [IsFiniteMeasure ν] (h : SU N)
    (a b : Fin N) :
    ∫ U, ((h * U : SU N) : Matrix (Fin N) (Fin N) ℂ) a b ∂ν =
      ((h : Matrix (Fin N) (Fin N) ℂ) * meanMat ν) a b := by
  simp only [Submonoid.coe_mul, Matrix.mul_apply, meanMat, Matrix.of_apply]
  rw [integral_finsetSum _ fun k _ =>
    (integrable_of_continuous_SU ν (continuous_entry k b)).const_mul _]
  simp only [integral_const_mul]

/-- `∫ (U h)ₐᵦ = (E[U] · h)ₐᵦ`. -/
theorem integral_mul_right_entry (ν : Measure (SU N)) [IsFiniteMeasure ν] (h : SU N)
    (a b : Fin N) :
    ∫ U, ((U * h : SU N) : Matrix (Fin N) (Fin N) ℂ) a b ∂ν =
      (meanMat ν * (h : Matrix (Fin N) (Fin N) ℂ)) a b := by
  simp only [Submonoid.coe_mul, Matrix.mul_apply, meanMat, Matrix.of_apply]
  rw [integral_finsetSum _ fun k _ =>
    (integrable_of_continuous_SU ν (continuous_entry a k)).mul_const _]
  simp only [integral_mul_const]

/-- A conjugation-invariant law has a mean that commutes with `SU(N)`. -/
theorem meanMat_commute (ν : Measure (SU N)) [IsFiniteMeasure ν]
    (hinv : ∀ h : SU N, MeasurePreserving (fun U => h * U * h⁻¹) ν ν) (h : SU N) :
    meanMat ν * (h : Matrix (Fin N) (Fin N) ℂ) = (h : Matrix (Fin N) (Fin N) ℂ) * meanMat ν := by
  ext a b
  rw [← integral_mul_left_entry, ← integral_mul_right_entry]
  have hm := hinv h
  have hF : Continuous fun V : SU N => ((V * h : SU N) : Matrix (Fin N) (Fin N) ℂ) a b :=
    (continuous_entry a b).comp (continuous_mul_const h)
  calc ∫ U, ((U * h : SU N) : Matrix (Fin N) (Fin N) ℂ) a b ∂ν
      = ∫ V, ((V * h : SU N) : Matrix (Fin N) (Fin N) ℂ) a b ∂(ν.map fun U => h * U * h⁻¹) := by
        rw [hm.map_eq]
    _ = ∫ U, ((h * U * h⁻¹ * h : SU N) : Matrix (Fin N) (Fin N) ℂ) a b ∂ν :=
        integral_map hm.measurable.aemeasurable hF.aestronglyMeasurable
    _ = ∫ U, ((h * U : SU N) : Matrix (Fin N) (Fin N) ℂ) a b ∂ν := by
        simp only [inv_mul_cancel_right]

/-- **The mean of a conjugation-invariant random `SU(N)` matrix is a scalar:**
`E[U] = (E[tr U] / N) · 1`. -/
theorem meanMat_eq_smul_one (hN : N ≠ 0) (ν : Measure (SU N)) [IsFiniteMeasure ν]
    (hinv : ∀ h : SU N, MeasurePreserving (fun U => h * U * h⁻¹) ν ν) :
    meanMat ν = ((∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ) ∂ν) / N) • 1 := by
  obtain ⟨c, hc⟩ := commute_SU_eq_smul_one (meanMat ν) fun g hg =>
    meanMat_commute ν hinv ⟨g, hg⟩
  have htr : trace (meanMat ν) = ∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ) ∂ν := by
    simp only [trace, diag, meanMat, Matrix.of_apply]
    rw [integral_finsetSum _ fun k _ => integrable_of_continuous_SU ν (continuous_entry k k)]
  rw [hc] at htr ⊢
  rw [← htr, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [mul_div_cancel_right₀ _ this]

/-! ### The one-plaquette law is conjugation invariant -/

theorem haarSU_conj (h : SU N) :
    MeasurePreserving (fun U => h * U * h⁻¹) (haarSU N) (haarSU N) :=
  (haarSU_mul_right h⁻¹).comp (haarSU_mul_left h)

theorem plaqDist_conj (β : ℝ) (h : SU N) :
    MeasurePreserving (fun U => h * U * h⁻¹) (plaqDist (haarSU N) β (reTr N))
      (plaqDist (haarSU N) β (reTr N)) := by
  have hT := haarSU_conj (N := N) h
  refine ⟨hT.measurable, ?_⟩
  rw [plaqDist, Measure.map_smul, map_withDensity_of_invariant hT
    (measurable_wt β continuous_reTr) fun U => by simp only [wt, reTr_isClassFunction h U]]
  exact hT.measurable.aemeasurable

/-- **One-plaquette mean (SU(N)).** Under the one-plaquette law `z⁻¹ exp(β Re tr U / N) dU`,
`E[U] = w · 1` with `w = E[tr U] / N`. -/
theorem meanMat_plaqDist (hN : N ≠ 0) (β : ℝ) :
    meanMat (plaqDist (haarSU N) β (reTr N)) =
      ((∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ) ∂(plaqDist (haarSU N) β (reTr N))) / N) • 1 :=
  have := plaqDist_isProbability (μ := haarSU N) β (continuous_reTr (N := N))
  meanMat_eq_smul_one hN _ (plaqDist_conj β)

end YangMills
