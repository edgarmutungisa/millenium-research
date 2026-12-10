/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Matrices commuting with SU(N) are scalars

`commute_SU_eq_smul_one`: if a complex `N × N` matrix commutes with every element of `SU(N)`, it is
a multiple of the identity. This is the form of Schur's lemma for the fundamental representation
that the non-abelian two-dimensional Wilson loop needs.

Proof: commuting with the diagonal matrix `diag(…, i, …, −i, …)` kills the off-diagonal entries;
commuting with a signed transposition matrix makes all diagonal entries equal.
-/
import YangMills.SUN

namespace YangMills

open Matrix Complex

variable {N : ℕ}

/-- The diagonal matrix with `i` in position `a`, `-i` in position `b`, `1` elsewhere. -/
def diagIJ (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun k => (if k = a then I else 1) * (if k = b then -I else 1)

theorem diagIJ_mem (a b : Fin N) (hab : a ≠ b) : diagIJ a b ∈ SU N := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [diagIJ, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext k
    by_cases ha : k = a <;> by_cases hb : k = b <;> simp [ha, hb, hab, Ne.symm hab]
  · rw [diagIJ, det_diagonal, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp

/-- A signed transposition: swaps the basis vectors `a` and `b`, with one sign change. -/
def swapIJ (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  (Equiv.swap a b).permMatrix ℂ * diagonal fun k => if k = a then -1 else 1

theorem swapIJ_mem (a b : Fin N) (hab : a ≠ b) : swapIJ a b ∈ SU N := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [swapIJ, star_eq_conjTranspose, conjTranspose_mul, diagonal_conjTranspose,
      conjTranspose_permMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    have : (diagonal fun i => (if i = a then (-1 : ℂ) else 1) *
        star (fun k : Fin N => if k = a then (-1 : ℂ) else 1) i) = 1 := by
      rw [← diagonal_one]; congr 1; funext k; by_cases h : k = a <;> simp [h]
    rw [this, Matrix.one_mul, ← permMatrix_mul]
    simp
  · rw [swapIJ, det_mul, det_permutation, Equiv.Perm.sign_swap hab, det_diagonal,
      Finset.prod_ite_eq']
    simp

theorem swapIJ_apply (a b : Fin N) (hab : a ≠ b) : swapIJ a b a b = 1 := by
  simp [swapIJ, mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hab]

/-- **Matrices commuting with `SU(N)` are scalars.** -/
theorem commute_SU_eq_smul_one (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀ g ∈ SU N, M * g = g * M) : ∃ c : ℂ, M = c • 1 := by
  -- off-diagonal entries vanish
  have hoff : ∀ a b : Fin N, a ≠ b → M a b = 0 := by
    intro a b hab
    have h := congrFun (congrFun (hM _ (diagIJ_mem a b hab)) a) b
    simp [diagIJ, mul_diagonal, diagonal_mul, hab, Ne.symm hab] at h
    have : (2 * I) * M a b = 0 := by linear_combination -h
    simpa [Complex.ext_iff] using this
  -- diagonal entries agree
  have hdiag : ∀ a b : Fin N, M a a = M b b := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    have h := congrFun (congrFun (hM _ (swapIJ_mem a b hab)) a) b
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a, Finset.sum_eq_single b] at h
    · rw [swapIJ_apply a b hab, mul_one, one_mul] at h; exact h
    · intro k _ hk; rw [hoff k b hk, mul_zero]
    · simp
    · intro k _ hk; rw [hoff a k (Ne.symm hk), zero_mul]
    · simp
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨M ⟨0, hN⟩ ⟨0, hN⟩, ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab; simp [hdiag a ⟨0, hN⟩]
    · simp [hoff a b hab, hab]

end YangMills
