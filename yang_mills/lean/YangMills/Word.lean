/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Integrating words in independent random SU(N) matrices

A *word* is a list of letters, each either a fixed complex matrix or a variable `j : ι`.
`evalW ℓ M` multiplies the letters, substituting the matrix `M j` for each variable `j`.

Main result, `integral_trace_evalW`: let `P j`, `j : ι`, be independent random `SU(N)` matrices
with common law `ν` whose mean is a scalar, `E[U] = c · 1`. If every variable occurs at most once
in the word, then

  `E[tr (word evaluated at P)] = tr (word evaluated at c · 1)`.

This is the engine of the exact non-abelian Wilson loop in two dimensions.
-/
import YangMills.Mean
import YangMills.Update

namespace YangMills

open MeasureTheory Measure Matrix Function

variable {N : ℕ} {ι : Type*}

/-- Evaluate a word: multiply its letters, substituting `M j` for the variable `j`. -/
def evalW (ℓ : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι)) (M : ι → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (ℓ.map (Sum.elim id M)).prod

/-- The variables of a word, in order, with repetitions. -/
def varsW (ℓ : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι)) : List ι := ℓ.filterMap Sum.getRight?

@[simp] theorem evalW_nil (M : ι → Matrix (Fin N) (Fin N) ℂ) : evalW [] M = 1 := rfl

@[simp] theorem evalW_cons (a : Matrix (Fin N) (Fin N) ℂ ⊕ ι) (ℓ) (M : ι → _) :
    evalW (a :: ℓ) M = Sum.elim id M a * evalW ℓ M := by
  simp [evalW]

@[simp] theorem varsW_cons_inl (C : Matrix (Fin N) (Fin N) ℂ) (ℓ : List (_ ⊕ ι)) :
    varsW (Sum.inl C :: ℓ) = varsW ℓ := by simp [varsW, List.filterMap_cons, Sum.getRight?]

@[simp] theorem varsW_cons_inr (k : ι) (ℓ : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι)) :
    varsW (Sum.inr k :: ℓ) = k :: varsW ℓ := by simp [varsW]

variable [DecidableEq ι]

theorem evalW_update_of_notMem (ℓ : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι)) (M : ι → _) (j : ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (hj : j ∉ varsW ℓ) : evalW ℓ (update M j A) = evalW ℓ M := by
  induction ℓ with
  | nil => rfl
  | cons a t ih =>
    rcases a with C | k
    · simp only [varsW_cons_inl] at hj; simp [ih hj]
    · simp only [varsW_cons_inr, List.mem_cons, not_or] at hj
      simp [ih hj.2, update_of_ne (Ne.symm hj.1)]

theorem evalW_update_split (ℓ : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι)) (M : ι → _) (j : ι)
    (hnd : (varsW ℓ).Nodup) (hj : j ∈ varsW ℓ) :
    ∃ X Y : Matrix (Fin N) (Fin N) ℂ, ∀ A, evalW ℓ (update M j A) = X * A * Y := by
  induction ℓ with
  | nil => simp [varsW] at hj
  | cons a t ih =>
    rcases a with C | k
    · simp only [varsW_cons_inl] at hnd hj
      obtain ⟨X, Y, h⟩ := ih hnd hj
      exact ⟨C * X, Y, fun A => by simp [h, Matrix.mul_assoc]⟩
    · simp only [varsW_cons_inr, List.nodup_cons] at hnd
      simp only [varsW_cons_inr, List.mem_cons] at hj
      by_cases hk : k = j
      · subst hk
        exact ⟨1, evalW t M, fun A => by
          simp [evalW_update_of_notMem t M k A hnd.1]⟩
      · obtain ⟨X, Y, h⟩ := ih hnd.2 (hj.resolve_left (Ne.symm hk))
        exact ⟨M k * X, Y, fun A => by simp [h, update_of_ne hk, Matrix.mul_assoc]⟩

omit [DecidableEq ι] in
theorem continuous_evalW (ℓ : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι)) :
    Continuous fun M : ι → Matrix (Fin N) (Fin N) ℂ => evalW ℓ M := by
  induction ℓ with
  | nil => exact continuous_const
  | cons a t ih =>
    simp only [evalW_cons]
    rcases a with C | k
    · exact continuous_const.matrix_mul ih
    · exact (continuous_apply k).matrix_mul ih

/-- `E[tr(X U Y)] = tr(X E[U] Y)`. -/
theorem integral_trace_mul_mul (ν : Measure (SU N)) [IsFiniteMeasure ν]
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U, trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y) ∂ν = trace (X * meanMat ν * Y) := by
  have key : ∀ V : Matrix (Fin N) (Fin N) ℂ,
      trace (X * V * Y) = ∑ b, ∑ c, V b c * (Y * X) c b := by
    intro V
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace]
    simp only [diag, Matrix.mul_apply]
  simp only [key]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
    (integrable_of_continuous_SU ν (continuous_entry b c)).mul_const _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ =>
    (integrable_of_continuous_SU ν (continuous_entry b c)).mul_const _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_mul_const]
  rfl

variable [Fintype ι]

/-- **Integrating a word.** Independent `SU(N)` variables with a scalar mean `c · 1` may be
replaced by `c · 1` inside the trace of any word in which each variable occurs at most once. -/
theorem integral_trace_evalW (ν : Measure (SU N)) [IsProbabilityMeasure ν]
    (c : ℂ) (hmean : meanMat ν = c • 1) (ℓ : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι))
    (hnd : (varsW ℓ).Nodup) :
    ∫ P, trace (evalW ℓ fun j => ((P j : SU N) : Matrix (Fin N) (Fin N) ℂ))
        ∂(Measure.pi fun _ : ι => ν) =
      trace (evalW ℓ fun _ => c • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  set Φ : (ι → Matrix (Fin N) (Fin N) ℂ) → ℂ := fun M => trace (evalW ℓ M) with hΦ
  have hΦc : Continuous Φ := (continuous_evalW ℓ).matrix_trace
  let mix : Finset ι → (ι → SU N) → ι → Matrix (Fin N) (Fin N) ℂ := fun S P j =>
    if j ∈ S then ((P j : SU N) : Matrix (Fin N) (Fin N) ℂ) else c • 1
  have hmixc : ∀ S, Continuous (mix S) := fun S => continuous_pi fun j => by
    by_cases hj : j ∈ S
    · simp only [mix, hj, ↓reduceIte]; exact continuous_subtypeVal.comp (continuous_apply j)
    · simp only [mix, hj, ↓reduceIte]; exact continuous_const
  have claim : ∀ S : Finset ι, ∫ P, Φ (mix S P) ∂(Measure.pi fun _ : ι => ν) =
      Φ fun _ => c • 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | insert j S hjS ih =>
      rw [integral_eq_integral_update ν j (f := fun P => Φ (mix (insert j S) P))
        ((hΦc.comp (hmixc _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      rw [← ih]
      refine integral_congr_ae (ae_of_all _ fun P => ?_)
      have hupd : ∀ u : SU N, mix (insert j S) (update P j u) =
          update (mix S P) j ((u : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
        intro u; funext k
        by_cases hk : k = j
        · subst hk; simp [mix]
        · simp [mix, hk]
      have hself : update (mix S P) j (c • 1) = mix S P := by
        rw [update_eq_iff]; exact ⟨by simp [mix, hjS], fun _ _ => rfl⟩
      simp only [hupd]
      by_cases hj : j ∈ varsW ℓ
      · obtain ⟨X, Y, h⟩ := evalW_update_split ℓ (mix S P) j hnd hj
        simp only [hΦ, h]
        rw [integral_trace_mul_mul, hmean, ← h, hself]
      · simp only [hΦ, evalW_update_of_notMem ℓ (mix S P) j _ hj]
        simp
  have := claim Finset.univ
  simpa [mix] using this

end YangMills
