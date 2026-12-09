/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# The gauge group SU(N) and the SU(N) Wilson action

`SU N` is Mathlib's `Matrix.specialUnitaryGroup (Fin N) ℂ`: complex `N × N` matrices `U` with
`star U * U = 1` and `det U = 1`.

The Wilson action uses `reTr U = Re (tr U) / N`, the normalised real trace. We prove:
* `reTr_conj` : it is a class function (the key step is `tr (A B) = tr (B A)`);
* `abs_reTr_le_one` : `|Re tr U / N| ≤ 1`, from the bound `‖U i j‖ ≤ 1` on unitary entries;
* `reTr_one` : it equals `1` at the identity (for `N ≥ 1`);
* gauge invariance, non-negativity and vanishing at `U = 1` for the SU(N) Wilson action.
-/
import YangMills.Lattice

namespace YangMills

open Matrix

/-- The special unitary group `SU(N)` as a group of complex matrices. -/
abbrev SU (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

variable {N : ℕ}

/-- The normalised real trace `Re (tr U) / N`. -/
noncomputable def reTr (N : ℕ) (U : SU N) : ℝ := (trace (U : Matrix (Fin N) (Fin N) ℂ)).re / N

/-- Matrix of an inverse in `SU N` is the conjugate transpose. -/
theorem SU.coe_inv (g : SU N) : ((g⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star (g : Matrix _ _ ℂ) :=
  rfl

/-- `star g * g = 1` for `g ∈ SU(N)`. -/
theorem SU.star_mul_self (g : SU N) : star (g : Matrix (Fin N) (Fin N) ℂ) * g = 1 :=
  g.prop.1.1

/-- The trace is unchanged by conjugation in `SU(N)`. -/
theorem trace_conj (g h : SU N) :
    trace ((g * h * g⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = trace (h : Matrix (Fin N) (Fin N) ℂ) := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, SU.coe_inv, trace_mul_comm, ← Matrix.mul_assoc,
    SU.star_mul_self, Matrix.one_mul]

/-- `reTr` is a class function. -/
theorem reTr_isClassFunction : IsClassFunction (reTr N) := by
  intro g h
  simp only [reTr, trace_conj]

/-- `|Re tr U| ≤ N` for `U ∈ SU(N)`. -/
theorem abs_re_trace_le (U : SU N) : |(trace (U : Matrix (Fin N) (Fin N) ℂ)).re| ≤ N := by
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := U.prop.1
  calc |(trace (U : Matrix (Fin N) (Fin N) ℂ)).re|
      ≤ ‖trace (U : Matrix (Fin N) (Fin N) ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i, (U : Matrix (Fin N) (Fin N) ℂ) i i‖ := rfl
    _ ≤ ∑ i, ‖(U : Matrix (Fin N) (Fin N) ℂ) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hU i i
    _ = N := by simp

/-- `-1 ≤ Re tr U / N ≤ 1` for `U ∈ SU(N)`. -/
theorem abs_reTr_le_one (U : SU N) : |reTr N U| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [reTr]
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [reTr, abs_div, abs_of_pos hN', div_le_one hN']
    exact abs_re_trace_le U

theorem reTr_le_one (U : SU N) : reTr N U ≤ 1 := (abs_le.mp (abs_reTr_le_one U)).2

/-- `reTr` of the identity is `1` when `N ≥ 1`. -/
theorem reTr_one (hN : 0 < N) : reTr N (1 : SU N) = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [reTr, hN']

variable {d L : ℕ} [NeZero L]

/-- The standard SU(N) Wilson action `β Σ_x Σ_{μ<ν} (1 - Re tr U_p / N)`. -/
noncomputable abbrev wilsonActionSU (N : ℕ) (β : ℝ) (U : GaugeField d L (SU N)) : ℝ :=
  wilsonAction (reTr N) β U

/-- **Gauge invariance of the SU(N) Wilson action.** -/
theorem wilsonActionSU_gaugeTransform (β : ℝ) (g : GaugeTransformation d L (SU N))
    (U : GaugeField d L (SU N)) :
    wilsonActionSU N β (gaugeTransform g U) = wilsonActionSU N β U :=
  wilsonAction_gaugeTransform reTr_isClassFunction β g U

/-- The SU(N) Wilson action is non-negative for `β ≥ 0`. -/
theorem wilsonActionSU_nonneg {β : ℝ} (hβ : 0 ≤ β) (U : GaugeField d L (SU N)) :
    0 ≤ wilsonActionSU N β U :=
  wilsonAction_nonneg reTr_le_one hβ U

/-- The SU(N) Wilson action vanishes on the trivial field (`N ≥ 1`). -/
theorem wilsonActionSU_one (hN : 0 < N) (β : ℝ) :
    wilsonActionSU N β (fun (_ : Site d L) (_ : Fin d) => (1 : SU N)) = 0 :=
  wilsonAction_one (reTr_one hN) β

end YangMills
