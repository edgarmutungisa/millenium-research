# Lesson 1: Feedback on the Exercises

Author: Mutungisa Edgar (submission); feedback written 9 December 2026
Submission: `submissions/01_SU2_worked_solutions.pdf`

**Overall: all three exercises are correct and well argued. Grade: excellent.** Each step is
stated and justified, which is the habit that matters most for what comes later.

## Exercise 1: correct
U* = [[ā, b̄], [−b, a]], all four entries of U*U are computed correctly, the off-diagonal terms
cancel for the right reason, and det U = |a|² + |b|² = 1. Nothing to change.

## Exercise 2: correct, with two refinements
1. In the step Tr((Mg⁻¹)g) = Tr(M), you are using **associativity**: (Mg⁻¹)g = M(g⁻¹g) = MI = M.
   It is true, but in a proof it should be named, because matrix multiplication is associative
   but not commutative, and that difference is exactly what this exercise is about.
2. Your proof covers 2 × 2 matrices. The same idea works for n × n in one line:
   Tr(AB) = Σᵢ Σⱼ Aᵢⱼ Bⱼᵢ = Σⱼ Σᵢ Bⱼᵢ Aᵢⱼ = Tr(BA). We need n × n for SU(3) and beyond.
   Mathlib already has this theorem (`Matrix.trace_mul_comm`), and we use it in Prompt 2.5.

## Exercise 3: correct
(a) You used "unitary matrices preserve length" directly. That is fine, since the lesson proved it.
The fully written-out version is ⟨Uv, Uv⟩ = ⟨v, U*Uv⟩ = ⟨v, v⟩ and ⟨λv, λv⟩ = λ̄λ⟨v, v⟩ = |λ|²⟨v, v⟩.
(b) Correct. One fine point you handled implicitly: the eigenvalues are counted with multiplicity,
so the case λ₁ = λ₂ = ±1 (U = ±I) is included, with θ = 0 or π.
(c) Correct, including the lower bound Re a ≥ −|a| ≥ −1.

## A note on the PDF
The bars over conjugates (ā, b̄) did not survive the PDF export: they show as black squares. The
mathematics is readable from context, but for future submissions write conj(a), or export with a
font that supports combining overlines, so a referee would never have to guess.
