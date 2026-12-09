/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Densities on finite products of probability spaces

General measure theory used for the exact two-dimensional solution:

* `map_withDensity_comp`: pushing forward `ν.withDensity (ρ ∘ φ)` along `φ` gives
  `(ν.map φ).withDensity ρ`;
* `pi_withDensity_prod`: a product density on a product of probability spaces gives the
  product of the measures with densities (independence);
* `pi_smul_const`: `Measure.pi (c • νᵢ) = c ^ (number of factors) • Measure.pi νᵢ`.
-/
import Mathlib

namespace YangMills

open MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal

theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {φ : α → β} (hφ : Measurable φ) {ρ : β → ℝ≥0∞} (hρ : Measurable ρ) :
    (ν.withDensity (ρ ∘ φ)).map φ = (ν.map φ).withDensity ρ := by
  ext s hs
  rw [map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    setLIntegral_map hs hρ hφ]
  rfl

theorem pi_withDensity_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (hfin : ∀ i, ∫⁻ a, f i a ∂μ i ≠ ∞) :
    (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) =
      Measure.pi fun i => (μ i).withDensity (f i) := by
  have : ∀ i, IsFiniteMeasure ((μ i).withDensity (f i)) := fun i =>
    isFiniteMeasure_withDensity (hfin i)
  symm
  refine pi_eq fun s hs => ?_
  have hbox : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (univ.pi s).indicator (fun x => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [hind]
  have hX : iIndepFun (fun i (x : ∀ i, α i) => (s i).indicator (f i) (x i)) (Measure.pi μ) :=
    iIndepFun_pi (X := fun i => (s i).indicator (f i))
      fun i => ((hf i).indicator (hs i)).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hX
    fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ← (measurePreserving_eval μ i).lintegral_comp ((hf i).indicator (hs i))]

theorem pi_smul_const {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (ν i)] (c : NNReal) :
    Measure.pi (fun i => c • ν i) = ((c : ℝ≥0∞) ^ Fintype.card ι) • Measure.pi ν := by
  refine pi_eq fun s hs => ?_
  rw [smul_apply, pi_pi, smul_eq_mul,
    Finset.prod_congr rfl fun i _ => Measure.coe_nnreal_smul_apply c (ν i) (s i),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end YangMills
