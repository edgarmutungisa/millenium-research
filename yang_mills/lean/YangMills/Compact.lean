/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# SU(N) is a compact topological group

Mathlib (at the pinned version) defines `Matrix.specialUnitaryGroup` as a group but does not record
that it is a compact topological group. We prove both facts here:

* `SU.continuous_inv`, giving `IsTopologicalGroup (SU N)`;
* `SU.isClosed` and `SU.isCompact`, giving `CompactSpace (SU N)`.

Compactness: SU(N) is closed (it is cut out by the continuous equations `star U * U = 1` and
`det U = 1`) and bounded (every entry of a unitary matrix has norm at most 1), so it is a closed
subset of the compact set of matrices with all entries in the closed unit disc.
-/
import YangMills.SUN

namespace YangMills

open Matrix Topology

variable {N : ℕ}

/-- Inversion in `SU N` is continuous (it is the conjugate transpose). -/
theorem SU.continuous_inv : Continuous (fun g : SU N => g⁻¹) := by
  refine continuous_induced_rng.mpr ?_
  show Continuous fun g : SU N => star (g : Matrix (Fin N) (Fin N) ℂ)
  exact continuous_star.comp continuous_subtypeVal

instance : ContinuousInv (SU N) := ⟨SU.continuous_inv⟩

instance : IsTopologicalGroup (SU N) where

/-- The set of matrices in `SU(N)`, as a subset of all complex matrices. -/
def suSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) := (SU N : Set (Matrix (Fin N) (Fin N) ℂ))

theorem mem_suSet {A : Matrix (Fin N) (Fin N) ℂ} :
    A ∈ suSet N ↔ star A * A = 1 ∧ A * star A = 1 ∧ A.det = 1 := by
  rw [suSet, SetLike.mem_coe, mem_specialUnitaryGroup_iff, Unitary.mem_iff]
  tauto

/-- `SU(N)` is a closed set of matrices. -/
theorem SU.isClosed : IsClosed (suSet N) := by
  have h1 : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | star A * A = 1} :=
    isClosed_eq ((continuous_star).matrix_mul continuous_id) continuous_const
  have h2 : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A * star A = 1} :=
    isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const
  have h3 : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have : suSet N = {A | star A * A = 1} ∩ {A | A * star A = 1} ∩ {A | A.det = 1} := by
    ext A; simp only [mem_suSet, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [this]
  exact (h1.inter h2).inter h3

/-- The compact set of matrices whose entries all lie in the closed unit disc. -/
noncomputable def unitBox (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N => Metric.closedBall (0 : ℂ) 1

theorem unitBox_isCompact : IsCompact (unitBox N) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1

theorem suSet_subset_unitBox : suSet N ⊆ unitBox N := by
  intro A hA
  have hU : A ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Unitary.mem_iff]
    exact ⟨(mem_suSet.mp hA).1, (mem_suSet.mp hA).2.1⟩
  show (A : Fin N → Fin N → ℂ) ∈ Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1
  refine Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

/-- `SU(N)` is a compact set of matrices. -/
theorem SU.isCompact : IsCompact (suSet N) :=
  unitBox_isCompact.of_isClosed_subset SU.isClosed suSet_subset_unitBox

/-- **SU(N) is a compact space.** -/
instance : CompactSpace (SU N) :=
  isCompact_iff_compactSpace.mp SU.isCompact

end YangMills
