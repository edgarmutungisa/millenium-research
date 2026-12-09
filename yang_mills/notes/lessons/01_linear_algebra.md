# Lesson 1: The Linear Algebra Behind Gauge Fields

Author: Mutungisa Edgar
Date: 9 December 2026
Reading: S. Axler, *Linear Algebra Done Right*, 4th ed., Chapters 6 (inner products) and 7
(operators on inner product spaces). Free PDF from the author's site or Springer.

Everything here is KNOWN, standard undergraduate material.

---

## 1. Complex numbers and the conjugate

A complex number is z = x + iy with i² = −1. Its **conjugate** is z̄ = x − iy, and
|z|² = z z̄ = x² + y². Conjugation reverses the sign of the imaginary part. You will use it constantly.

## 2. The complex inner product and the adjoint

For column vectors u, v in ℂⁿ the **inner product** is

  ⟨u, v⟩ = ū₁v₁ + ū₂v₂ + … + ūₙvₙ.

The conjugate on the first vector makes ⟨v, v⟩ = |v₁|² + … + |vₙ|² a non-negative real number: the
squared length of v.

The **adjoint** (conjugate transpose) of a matrix A is A*: transpose it, then conjugate every
entry. Its defining property is ⟨Au, v⟩ = ⟨u, A*v⟩. In physics books it is written A†.

## 3. Unitary matrices and SU(N)

A square matrix U is **unitary** if U*U = I. Then U preserves lengths and angles:
⟨Uu, Uv⟩ = ⟨u, U*Uv⟩ = ⟨u, v⟩. Unitary matrices are the complex version of rotations.

The **special unitary group** SU(N) is the set of N × N unitary matrices with determinant 1.
It is a group: the product of two such matrices is another, and so is the inverse U⁻¹ = U*.

**Why we care.** In lattice gauge theory a gauge field is a choice of one matrix U_e in SU(N) for
every link e of the lattice. SU(2) and SU(3) are the cases physics cares about.

## 4. The trace and its key property

The **trace** of a square matrix is the sum of its diagonal entries: Tr A = A₁₁ + … + Aₙₙ.
It is also the sum of the eigenvalues (counted with multiplicity), and the determinant is their product.

The key property is **Tr(AB) = Tr(BA)**, even though AB ≠ BA in general.

**Why we care.** A gauge transformation changes a matrix M into g M g⁻¹ for some g in the gauge
group. Because of Tr(AB) = Tr(BA), the trace does not change: Tr(g M g⁻¹) = Tr(M). This is exactly
why the Wilson action, built from traces of products of link matrices around plaquettes, is gauge
invariant. You will prove the core of this in Exercise 2, and in Prompt 2.5 we prove the full
statement in Lean.

## 5. Eigenvalues of unitary matrices

If Uv = λv with v ≠ 0 and U unitary, then the eigenvalue λ lies on the unit circle: |λ| = 1. So
λ = e^{iθ} = cos θ + i sin θ for some angle θ.

**Why we care.** The Wilson action uses Re Tr U for plaquette matrices U. For SU(2), Exercise 3 shows
that Tr U is real and lies between −2 and 2. That bounded range is one reason strong-coupling
expansions converge.

---

## Exercises

Send me your answers in the chat. Write each step and say why it is true. Partial answers are fine;
explaining where you got stuck is useful too.

**Exercise 1 (a concrete SU(2) matrix).** Let a and b be complex numbers with |a|² + |b|² = 1, and

  U = [ a   −b̄ ]
      [ b    ā ].

(a) Compute U* (the conjugate transpose).
(b) Compute U*U and show it equals the identity matrix I.
(c) Compute det U and show it equals 1.
Conclude that U is in SU(2). (Fact for later, KNOWN: every element of SU(2) has this form.)

**Exercise 2 (the trace is cyclic).** Let A and B be 2 × 2 matrices with entries
A = [[a₁₁, a₁₂], [a₂₁, a₂₂]] and similarly for B.
(a) Write out the diagonal entries of AB and of BA, and show that Tr(AB) = Tr(BA).
(b) Using (a) and associativity of matrix multiplication, show that Tr(g M g⁻¹) = Tr(M) for any
invertible 2 × 2 matrix g and any 2 × 2 matrix M. (Hint: set A = g and B = M g⁻¹.)

**Exercise 3 (the trace of an SU(2) matrix is real and bounded).**
(a) Let U be unitary and Uv = λv with v ≠ 0. By computing ⟨Uv, Uv⟩ in two ways, show |λ| = 1.
(b) A 2 × 2 matrix in SU(2) has two eigenvalues λ₁, λ₂ with λ₁λ₂ = det U = 1. Using (a), show that
λ₂ = λ̄₁, and hence that Tr U = λ₁ + λ₂ = 2 cos θ for some real θ.
(c) Conclude that −2 ≤ Tr U ≤ 2. Check this against the matrix of Exercise 1, where Tr U = a + ā = 2 Re a.
