/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Resampling one coordinate of an independent family

`measurePreserving_update`: if `P` has independent coordinates with law `ν` and `u` is an
independent copy, then replacing the `j`-th coordinate of `P` by `u` gives again a family with
independent coordinates of law `ν`. Consequence (`integral_eq_integral_update`): one coordinate can
be integrated out separately (a Fubini-type formula).
-/
import Mathlib

namespace YangMills

open MeasureTheory Measure Set Function

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  (ν : Measure α) [IsProbabilityMeasure ν]

theorem measurePreserving_update (j : ι) :
    MeasurePreserving (fun p : (ι → α) × α => update p.1 j p.2)
      ((Measure.pi fun _ => ν).prod ν) (Measure.pi fun _ => ν) := by
  have hm : Measurable fun p : (ι → α) × α => update p.1 j p.2 :=
    measurable_update'
  refine ⟨hm, ?_⟩
  symm
  refine pi_eq fun s hs => ?_
  have hpre : (fun p : (ι → α) × α => update p.1 j p.2) ⁻¹' univ.pi s =
      univ.pi (update s j univ) ×ˢ s j := by
    ext ⟨P, u⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, by simpa using h j⟩
      by_cases hk : k = j
      · subst hk; simp
      · simpa [update_of_ne hk, hk] using h k
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = j
      · subst hk; simpa using h2
      · simpa [update_of_ne hk, hk] using h1 k
  have hms : ∀ k, MeasurableSet (update s j univ k) := fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simpa [update_of_ne hk] using hs k
  rw [map_apply hm (MeasurableSet.univ_pi hs), hpre, prod_prod, pi_pi]
  have h1 : ∏ k, ν (update s j univ k) = ∏ k ∈ Finset.univ.erase j, ν (s k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [update_self, measure_univ, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h1, mul_comm, Finset.mul_prod_erase _ (fun k => ν (s k)) (Finset.mem_univ j)]

/-- Integrating out one coordinate. -/
theorem integral_eq_integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ι) {f : (ι → α) → E} (hf : Integrable f (Measure.pi fun _ => ν)) :
    ∫ P, f P ∂(Measure.pi fun _ => ν) =
      ∫ P, ∫ u, f (update P j u) ∂ν ∂(Measure.pi fun _ => ν) := by
  have hmp := measurePreserving_update ν j
  have hint := hmp.integrable_comp_of_integrable hf
  calc ∫ P, f P ∂(Measure.pi fun _ => ν)
      = ∫ p, f p ∂((((Measure.pi fun _ => ν).prod ν)).map fun p => update p.1 j p.2) := by
        rw [hmp.map_eq]
    _ = ∫ p, f (update p.1 j p.2) ∂((Measure.pi fun _ => ν).prod ν) := by
        rw [integral_map hmp.measurable.aemeasurable]
        rw [hmp.map_eq]; exact hf.aestronglyMeasurable
    _ = _ := integral_prod _ hint

end YangMills
