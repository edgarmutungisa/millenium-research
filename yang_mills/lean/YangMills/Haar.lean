/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Two-sided invariance of normalised Haar measure on a compact group

Mathlib defines Haar measure as a *left*-invariant measure. On a compact group the normalised
Haar measure is also *right*-invariant and invariant under `g ↦ g⁻¹` (compact groups are
unimodular). Mathlib proves inversion invariance only for commutative groups, so we prove both
facts here for an arbitrary compact group.

Main results:
* `isMulRightInvariant_of_compact`: `μ(E g) = μ(E)` for every `g`;
* `isInvInvariant_of_compact`: `μ(E⁻¹) = μ(E)`;
* instances of both for `haarSU N`.
-/
import YangMills.Measure

namespace YangMills

open MeasureTheory Measure Set

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- On a compact group, a left-invariant probability measure is right-invariant. -/
theorem isMulRightInvariant_of_compact (μ : Measure G) [IsHaarMeasure μ]
    [IsProbabilityMeasure μ] : IsMulRightInvariant μ := by
  constructor
  intro g
  have h := isMulInvariant_eq_smul_of_compactSpace (μ.map (· * g)) μ
  set c := haarScalarFactor (μ.map (· * g)) μ
  have hc : (c : ENNReal) = 1 := by
    have := congrArg (fun ν : Measure G => ν univ) h
    simp only [Measure.coe_nnreal_smul_apply, measure_univ, mul_one] at this
    exact this.symm
  rw [h, show c = 1 by exact_mod_cast hc, one_smul]

/-- On a compact group, a left-invariant probability measure is invariant under inversion. -/
theorem isInvInvariant_of_compact (μ : Measure G) [IsHaarMeasure μ]
    [IsProbabilityMeasure μ] : IsInvInvariant μ := by
  have := isMulRightInvariant_of_compact μ
  constructor
  have : IsProbabilityMeasure μ.inv := by rw [Measure.inv]; infer_instance
  have h := isMulInvariant_eq_smul_of_compactSpace μ.inv μ
  set c := haarScalarFactor μ.inv μ
  have hc : (c : ENNReal) = 1 := by
    have := congrArg (fun ν : Measure G => ν univ) h
    simp only [Measure.coe_nnreal_smul_apply, measure_univ, mul_one] at this
    exact this.symm
  rw [h, show c = 1 by exact_mod_cast hc, one_smul]

end General

/-! ### The case of SU(N) -/

variable {N : ℕ}

instance : IsMulRightInvariant (haarSU N) := isMulRightInvariant_of_compact _

instance : IsInvInvariant (haarSU N) := isInvInvariant_of_compact _

/-- Right multiplication by a fixed matrix preserves Haar measure on SU(N). -/
theorem haarSU_mul_right (g : SU N) :
    MeasurePreserving (· * g) (haarSU N) (haarSU N) :=
  measurePreserving_mul_right _ g

/-- Left multiplication by a fixed matrix preserves Haar measure on SU(N). -/
theorem haarSU_mul_left (g : SU N) :
    MeasurePreserving (g * ·) (haarSU N) (haarSU N) :=
  measurePreserving_mul_left _ g

/-- Inversion preserves Haar measure on SU(N). -/
theorem haarSU_inv : MeasurePreserving (fun g : SU N => g⁻¹) (haarSU N) (haarSU N) :=
  measurePreserving_inv _

end YangMills
