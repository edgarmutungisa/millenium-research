/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Two-dimensional U(1) lattice gauge theory: the area law

The gauge group is `U(1)`, Mathlib's `Circle` (complex numbers of modulus one). The Wilson
weight is `exp(β Re U_p)` and the Wilson loop observable is the complex number `W` itself.

Main result: `u1_area_law`. On the open `L × T` rectangle, for every real `β`, there is
`0 ≤ q < 1` with `‖E[W]‖ = q ^ (L T)`. (Classically `q = I₁(β)/I₀(β)`; that identification with
Bessel functions is not formalised here.)
-/
import YangMills.TwoD

namespace YangMills

open MeasureTheory Measure TopologicalSpace

/-- The normalised Haar measure on `U(1)`. -/
noncomputable def haarCircle : Measure Circle := Measure.haarMeasure ⊤

instance : haarCircle.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

instance : IsProbabilityMeasure haarCircle :=
  ⟨by simpa [haarCircle] using (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Circle)))⟩

/-- The inclusion `U(1) → ℂ`, a continuous unitary character. -/
def circleChar : Circle →* ℂ := Circle.coeHom

theorem continuous_circleChar : Continuous circleChar := continuous_subtypeVal

/-- **Area law for two-dimensional U(1) lattice gauge theory with free boundary.** For every
real `β` there is `0 ≤ q < 1`, independent of the lattice size, such that the Wilson loop around
the `L × T` rectangle satisfies `‖E[W]‖ = q ^ (L T)`. -/
theorem u1_area_law (β : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ L T : ℕ,
      ‖∫ U, circleChar (wilson2 U) ∂(ym2 haarCircle β (fun z : Circle => (z : ℂ).re) L T)‖ =
        q ^ (L * T) := by
  have hre : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtypeVal
  refine area_law_abelian (G := Circle) haarCircle β hre
    circleChar continuous_circleChar (fun g => Circle.norm_coe g) ⟨Circle.exp Real.pi, ?_⟩
  change ((Circle.exp Real.pi : Circle) : ℂ) ≠ 1
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  norm_num

end YangMills
