/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Flat versus nested product measures

`measurePreserving_curry_pi`: currying `ι × κ → X` to `ι → κ → X` carries the product of
`|ι|·|κ|` copies of a probability measure `ν` to the nested product `∏ᵢ ∏ₖ ν`.
-/
import Mathlib

namespace YangMills

open MeasureTheory Measure Set

theorem measurePreserving_curry_pi {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X) (Measure.pi fun _ : ι × κ => ν)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν) := by
  refine ⟨(MeasurableEquiv.curry ι κ X).measurable, ?_⟩
  set C : Set (Set (κ → X)) := univ.pi '' univ.pi fun _ => {s : Set X | MeasurableSet s}
  have hCm : ∀ s ∈ C, MeasurableSet s := by
    rintro _ ⟨b, hb, rfl⟩
    exact MeasurableSet.univ_pi fun k => hb k (mem_univ k)
  have huniv : (univ : Set (κ → X)) ∈ C :=
    ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, pi_univ _⟩
  symm
  refine pi_eq_generateFrom (C := fun _ => C) (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => ⟨fun _ => univ, fun _ => huniv, fun _ => measure_lt_top _ _, iUnion_const _⟩) ?_
  intro s hs
  choose b hb hbs using hs
  rw [MeasurableEquiv.map_apply]
  have hpre : (MeasurableEquiv.curry ι κ X) ⁻¹' univ.pi s = univ.pi fun j => b j.1 j.2 := by
    ext P
    simp only [mem_preimage, mem_univ_pi, MeasurableEquiv.coe_curry]
    constructor
    · intro h j
      have := h j.1
      rw [← hbs j.1, mem_univ_pi] at this
      exact this j.2
    · intro h i
      rw [← hbs i, mem_univ_pi]
      exact fun k => h (i, k)
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hbs i, Measure.pi_pi]

end YangMills
