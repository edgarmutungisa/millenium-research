/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Gauge invariance of the lattice Yang-Mills measure, and Elitzur's theorem

Main results:
* `linkMeasure_gaugeTransform`: every gauge transformation preserves the product Haar measure
  on links (lemma W2 of `notes/plan_2_6.md`);
* `yangMillsMeasure_gaugeTransform`: every gauge transformation preserves the lattice Yang-Mills
  measure (lemma W3);
* `integral_link_entry_eq_zero`: **Elitzur's theorem** for a single link. If `N ≥ 2` and
  `L ≥ 2`, every matrix entry of a link variable has expectation zero under the Yang-Mills
  measure, for every real `β` (lemma W4). Source: S. Elitzur, Phys. Rev. D 12 (1975) 3978.
-/
import YangMills.Haar

namespace YangMills

open MeasureTheory Measure Set
open scoped ENNReal

/-- A measure-preserving map that leaves a density unchanged also preserves the measure with
that density. -/
theorem map_withDensity_of_invariant {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {T : α → α} (hT : MeasurePreserving T ν ν) {ρ : α → ℝ≥0∞} (hρ : Measurable ρ)
    (hinv : ∀ a, ρ (T a) = ρ a) : (ν.withDensity ρ).map T = ν.withDensity ρ := by
  ext s hs
  rw [map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (hT.measurable hs), ← lintegral_indicator hs,
    ← hT.lintegral_comp (hρ.indicator hs)]
  congr 1
  funext a
  by_cases h : T a ∈ s
  · simp [Set.indicator, h, hinv]
  · simp [Set.indicator, h]

variable {d L N : ℕ} [NeZero L]

/-- **Lemma W2.** A gauge transformation preserves the product Haar measure on links. -/
theorem linkMeasure_gaugeTransform (g : GaugeTransformation d L (SU N)) :
    MeasurePreserving (gaugeTransform g) (linkMeasure d L N) (linkMeasure d L N) := by
  unfold linkMeasure
  have hin : ∀ x : Site d L, MeasurePreserving
      (fun u : Fin d → SU N => fun μ => g x * u μ * (g (x.step μ))⁻¹)
      (Measure.pi fun _ => haarSU N) (Measure.pi fun _ => haarSU N) := fun x =>
    measurePreserving_pi (ι := Fin d) _ _ fun μ =>
      (haarSU_mul_right _).comp (haarSU_mul_left (g x))
  exact measurePreserving_pi (ι := Site d L) _ _ hin

theorem boltzmann_gaugeTransform (β : ℝ) (g : GaugeTransformation d L (SU N))
    (U : GaugeField d L (SU N)) : boltzmann d L N β (gaugeTransform g U) = boltzmann d L N β U := by
  simp only [boltzmann, wilsonActionSU_gaugeTransform]

/-- **Lemma W3.** The lattice Yang-Mills measure is invariant under every gauge
transformation. -/
theorem yangMillsMeasure_gaugeTransform (β : ℝ) (g : GaugeTransformation d L (SU N)) :
    MeasurePreserving (gaugeTransform g) (yangMillsMeasure d L N β) (yangMillsMeasure d L N β) := by
  have hT := linkMeasure_gaugeTransform (N := N) g
  refine ⟨hT.measurable, ?_⟩
  rw [yangMillsMeasure, Measure.map_smul,
    map_withDensity_of_invariant hT (measurable_boltzmann β) (boltzmann_gaugeTransform β g)]
  exact hT.measurable.aemeasurable

/-! ### Elitzur's theorem -/

/-- The primitive `N`-th root of unity `exp(2πi/N)`. -/
noncomputable def rootOfUnity (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem isPrimitiveRoot_rootOfUnity (hN : N ≠ 0) : IsPrimitiveRoot (rootOfUnity N) N :=
  Complex.isPrimitiveRoot_exp N hN

/-- The centre element `ω · 1` of `SU(N)`, with `ω = exp(2πi/N)`. -/
noncomputable def centreSU (N : ℕ) (hN : N ≠ 0) : SU N :=
  ⟨rootOfUnity N • (1 : Matrix (Fin N) (Fin N) ℂ), by
    have hp := isPrimitiveRoot_rootOfUnity hN
    have hn : ‖rootOfUnity N‖ = 1 := hp.norm'_eq_one hN
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul]
      have : rootOfUnity N * star (rootOfUnity N) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
      rw [this, one_smul]
    · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hp.pow_eq_one]⟩

theorem centreSU_coe (hN : N ≠ 0) :
    ((centreSU N hN : SU N) : Matrix (Fin N) (Fin N) ℂ) = rootOfUnity N • 1 := rfl

/-- The gauge transformation equal to the centre element at the site `x` and to `1` elsewhere. -/
noncomputable def centreAt (hN : N ≠ 0) (x : Site d L) : GaugeTransformation d L (SU N) :=
  fun y => if y = x then centreSU N hN else 1

omit [NeZero L] in
theorem continuous_linkEntry (x : Site d L) (μ : Fin d) (i j : Fin N) :
    Continuous fun U : GaugeField d L (SU N) => ((U x μ : SU N) : Matrix (Fin N) (Fin N) ℂ) i j :=
  (continuous_subtypeVal.comp ((continuous_apply μ).comp (continuous_apply x))).matrix_elem i j

/-- **Elitzur's theorem (lemma W4).** For `N ≥ 2` and `L ≥ 2`, every matrix entry of a single
link variable has expectation zero under the lattice Yang-Mills measure, at every `β`. -/
theorem integral_link_entry_eq_zero (hN : 2 ≤ N) (hL : 2 ≤ L) (β : ℝ) (x : Site d L)
    (μ : Fin d) (i j : Fin N) :
    ∫ U, ((U x μ : SU N) : Matrix (Fin N) (Fin N) ℂ) i j ∂(yangMillsMeasure d L N β) = 0 := by
  have hN0 : N ≠ 0 := by omega
  set F : GaugeField d L (SU N) → ℂ := fun U => ((U x μ : SU N) : Matrix (Fin N) (Fin N) ℂ) i j
  set g := centreAt (d := d) (L := L) hN0 x
  have hT := yangMillsMeasure_gaugeTransform (N := N) β g
  -- the neighbour `x + e_μ` is a different site, because `L ≥ 2`
  have hstep : x.step μ ≠ x := by
    intro h
    have h1 := congrFun h μ
    simp only [Site.step, Pi.add_apply, add_eq_left] at h1
    have : (unitVec μ : Fin d → ZMod L) μ = 1 := by simp [unitVec]
    rw [this] at h1
    have : Fact (1 < L) := ⟨hL⟩
    exact one_ne_zero h1
  have hF : ∀ U, F (gaugeTransform g U) = rootOfUnity N * F U := by
    intro U
    simp only [F, gaugeTransform, g, centreAt, hstep, ↓reduceIte, inv_one, mul_one,
      Submonoid.coe_mul, centreSU_coe, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      smul_eq_mul]
  have hInt : ∫ U, F U ∂(yangMillsMeasure d L N β) =
      rootOfUnity N * ∫ U, F U ∂(yangMillsMeasure d L N β) := by
    conv_lhs => rw [← hT.map_eq]
    rw [integral_map hT.measurable.aemeasurable
      (continuous_linkEntry x μ i j).aestronglyMeasurable]
    rw [integral_congr_ae (ae_of_all _ hF), integral_const_mul]
  have hω : rootOfUnity N ≠ 1 := (isPrimitiveRoot_rootOfUnity hN0).ne_one (by omega)
  have : (1 - rootOfUnity N) * ∫ U, F U ∂(yangMillsMeasure d L N β) = 0 := by
    rw [sub_mul, one_mul, ← hInt, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω.symm)

end YangMills
