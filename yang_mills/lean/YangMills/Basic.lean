/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

Workspace test file. These theorems are elementary and KNOWN; they exist only to
confirm that Lean and Mathlib are installed correctly and to show what a clean
`#print axioms` report looks like.
-/
import Mathlib

namespace YangMills.Test

open Finset

/-- The sum of the first `n` odd numbers, 1 + 3 + ... + (2n - 1), equals `n ^ 2`. -/
theorem sum_first_odds (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring

/-- A product of two orthogonal matrices is orthogonal. Gauge groups such as SU(2) are
groups of matrices like these, so this uses the part of Mathlib we will rely on later. -/
theorem orthogonal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    A * B ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  Submonoid.mul_mem _ hA hB

end YangMills.Test

#print axioms YangMills.Test.sum_first_odds
#print axioms YangMills.Test.orthogonal_mul
