/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Centre twists and factorisation (abstract finite lattice)

* `twist z T`: multiply every link in `T` on the left by `z`. It preserves product Haar measure.
* `integral_eq_zero_of_twist`: if a twist multiplies an integrand by a constant `c ≠ 1`, the
  integral is zero. With `z` in the centre of `SU(N)`, this is the mechanism behind the
  strong-coupling area law: a non-vanishing term must contain a plaquette that the twist changes.
* `integral_mul_of_local`: under product Haar measure, functions of disjoint sets of links are
  independent: `∫ F G = ∫ F · ∫ G`.
-/
import YangMills.StrongCoupling

namespace YangMills

open MeasureTheory Measure Set Function Matrix

variable {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Multiply every link in `T` on the left by `z`. -/
def twist (z : SU N) (T : Finset E) (U : E → SU N) : E → SU N :=
  fun e => if e ∈ T then z * U e else U e

theorem twist_measurePreserving (z : SU N) (T : Finset E) :
    MeasurePreserving (twist z T) (Measure.pi fun _ : E => haarSU N)
      (Measure.pi fun _ : E => haarSU N) := by
  have h := measurePreserving_pi (fun _ : E => haarSU N) (fun _ : E => haarSU N)
    (f := fun e (g : SU N) => if e ∈ T then z * g else g) (fun e => by
      by_cases he : e ∈ T
      · simp only [he, ↓reduceIte]; exact haarSU_mul_left z
      · simp only [he, ↓reduceIte]; exact MeasurePreserving.id _)
  exact h

/-- **Twist vanishing.** If `F ∘ twist = c · F` with `c ≠ 1`, then `∫ F = 0`. -/
theorem integral_eq_zero_of_twist (z : SU N) (T : Finset E) {F : (E → SU N) → ℂ}
    (hF : Continuous F) {c : ℂ} (hc : c ≠ 1) (htw : ∀ U, F (twist z T U) = c * F U) :
    ∫ U, F U ∂(Measure.pi fun _ : E => haarSU N) = 0 := by
  have hmp := twist_measurePreserving z T
  have h1 : ∫ U, F U ∂(Measure.pi fun _ : E => haarSU N) =
      c * ∫ U, F U ∂(Measure.pi fun _ : E => haarSU N) := by
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable]
    simp only [htw, integral_const_mul]
  have : (1 - c) * ∫ U, F U ∂(Measure.pi fun _ : E => haarSU N) = 0 := by
    rw [sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc.symm)

/-- **Independence of disjoint link sets** under product Haar measure. -/
theorem integral_mul_of_local (A : Finset E) {F G : (E → SU N) → ℂ}
    (hF : ∀ U V, (∀ e ∈ A, U e = V e) → F U = F V)
    (hG : ∀ U V, (∀ e, e ∉ A → U e = V e) → G U = G V) :
    ∫ U, F U * G U ∂(Measure.pi fun _ : E => haarSU N) =
      (∫ U, F U ∂(Measure.pi fun _ : E => haarSU N)) *
        ∫ U, G U ∂(Measure.pi fun _ : E => haarSU N) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : E => haarSU N) (fun x : E => x ∈ A)
  let eA := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => SU N) (fun x : E => x ∈ A)
  have key := fun (f : (Subtype (fun x : E => x ∈ A) → SU N) → ℂ)
      (g : (Subtype (fun x : E => ¬ x ∈ A) → SU N) → ℂ) =>
    (hmp.integral_comp' (fun z => f z.1 * g z.2)).trans (integral_prod_mul f g)
  let F' := fun (u : Subtype (fun x : E => x ∈ A) → SU N) => F fun e => if h : e ∈ A then u ⟨e, h⟩ else 1
  let G' := fun (v : Subtype (fun x : E => ¬ x ∈ A) → SU N) => G fun e => if h : e ∈ A then 1 else v ⟨e, h⟩
  have hF' : ∀ U : E → SU N, F U = F' (eA U).1 := fun U => hF _ _ fun e he => by
    simp only [he, ↓reduceDIte]; rfl
  have hG' : ∀ U : E → SU N, G U = G' (eA U).2 := fun U => hG _ _ fun e he => by
    simp only [he, ↓reduceDIte]; rfl
  have e1 := key F' fun _ => 1
  have e2 := key (fun _ => 1) G'
  have e3 := key F' G'
  simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul] at e1 e2
  have hF'' := (show ∫ U, F U ∂(Measure.pi fun _ : E => haarSU N) =
      ∫ U, F' (eA U).1 ∂(Measure.pi fun _ : E => haarSU N) from by
    congr 1; funext U; exact hF' U).trans e1
  have hG'' := (show ∫ U, G U ∂(Measure.pi fun _ : E => haarSU N) =
      ∫ U, G' (eA U).2 ∂(Measure.pi fun _ : E => haarSU N) from by
    congr 1; funext U; exact hG' U).trans e2
  have hFG := (show ∫ U, F U * G U ∂(Measure.pi fun _ : E => haarSU N) =
      ∫ U, F' (eA U).1 * G' (eA U).2 ∂(Measure.pi fun _ : E => haarSU N) from by
    congr 1; funext U; rw [hF' U, hG' U]).trans e3
  rw [hFG, hF'', hG'']

end YangMills
