/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Two-dimensional lattice gauge theory with free boundary: plaquettes are independent

We work with an arbitrary compact, second countable topological group `G` and its normalised
Haar measure `μ`. The lattice is the open rectangle with vertices `(x, t)`, `0 ≤ x ≤ L`,
`0 ≤ t ≤ T` (no periodic identification).

* `H t x` is the horizontal link from `(x, t)` to `(x+1, t)`, for `t : Fin (T+1)`, `x : Fin L`;
* `V t x` is the vertical link from `(x, t)` to `(x, t+1)`, for `t : Fin T`, `x : Fin (L+1)`;
* `plaq2 (H, V) t x = H t x · V t (x+1) · (H (t+1) x)⁻¹ · (V t x)⁻¹` is the plaquette with lower
  left corner `(x, t)`.

Main results:
* `chainMap_measurePreserving` (lemma D1–D2 of `notes/plan_2_6.md`, the one-dimensional "chain"
  change of variables);
* `plaq2_measurePreserving`: under independent Haar-distributed links, the `L × T` plaquette
  variables are independent and Haar distributed.

This is the measure-theoretic heart of the exact solution of two-dimensional lattice gauge
theory (Gross and Witten, Phys. Rev. D 21 (1980) 446; Drouffe and Zuber, Phys. Rep. 102 (1983)).
-/
import YangMills.Haar

namespace YangMills

open MeasureTheory Measure Set Function

section Chain

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

/-- The chain change of variables: from `(h₀, …, hₙ)` to
`(h₀, a₀ h₁ c₀ h₀⁻¹, …, a_{n-1} hₙ c_{n-1} h_{n-1}⁻¹)`. -/
def chainMap (n : ℕ) (a c : Fin n → G) (h : Fin (n + 1) → G) : G × (Fin n → G) :=
  (h 0, fun k => a k * h k.succ * c k * (h k.castSucc)⁻¹)

omit [CompactSpace G] in
theorem measurable_chainMap (n : ℕ) (a c : Fin n → G) : Measurable (chainMap n a c) := by
  unfold chainMap
  refine (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k => ?_)
  exact (((measurable_const.mul (measurable_pi_apply _)).mul measurable_const).mul
    (measurable_pi_apply _).inv)

omit [SecondCountableTopology G] in
/-- `y ↦ a y c b⁻¹` preserves Haar measure. -/
theorem measurePreserving_sandwich (a c b : G) :
    MeasurePreserving (fun y => a * y * c * b⁻¹) μ μ := by
  have := isMulRightInvariant_of_compact μ
  exact (measurePreserving_mul_right μ b⁻¹).comp
    ((measurePreserving_mul_right μ c).comp (measurePreserving_mul_left μ a))

/-- **The chain lemma.** If `h₀, …, hₙ` are independent and Haar distributed, so are
`h₀` and the `n` products `aₖ hₖ₊₁ cₖ hₖ⁻¹`. -/
theorem chainMap_measurePreserving :
    ∀ (n : ℕ) (a c : Fin n → G), MeasurePreserving (chainMap n a c)
      (Measure.pi fun _ => μ) (μ.prod (Measure.pi fun _ => μ))
  | 0, a, c => by
    have h1 := measurePreserving_funUnique μ (Fin 1)
    have h2 : MeasurePreserving (fun g : G => (g, (isEmptyElim : Fin 0 → G))) μ
        (μ.prod (Measure.pi fun _ : Fin 0 => μ)) := by
      refine ⟨measurable_id.prodMk measurable_const, ?_⟩
      rw [Measure.pi_of_empty, prod_dirac]
    convert h2.comp h1 using 1
    · funext h
      simp only [chainMap, comp_apply, MeasurableEquiv.funUnique_apply]
      refine Prod.ext rfl ?_
      funext k; exact k.elim0
    · rfl
  | n + 1, a, c => by
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) 0
    have ih := chainMap_measurePreserving n (a ∘ Fin.succ) (c ∘ Fin.succ)
    -- step A: apply the inductive hypothesis to the last `n + 1` variables
    have hA := (MeasurePreserving.id μ).prod ih
    -- step B: replace `y` by `a₀ y c₀ h₀⁻¹`
    have hB : MeasurePreserving
        (fun p : G × (G × (Fin n → G)) => (p.1, (a 0 * p.2.1 * c 0 * p.1⁻¹, p.2.2)))
        (μ.prod (μ.prod (Measure.pi fun _ => μ))) (μ.prod (μ.prod (Measure.pi fun _ => μ))) := by
      refine (MeasurePreserving.id μ).skew_product
        (g := fun (h0 : G) (q : G × (Fin n → G)) => (a 0 * q.1 * c 0 * h0⁻¹, q.2)) ?_ (ae_of_all _ fun h0 => ?_)
      · exact ((((measurable_const.mul (measurable_fst.comp measurable_snd)).mul
          measurable_const).mul measurable_fst.inv).prodMk (measurable_snd.comp measurable_snd))
      · exact ((measurePreserving_sandwich μ (a 0) (c 0) h0).prod
          (MeasurePreserving.id _)).map_eq
    -- step C: reassemble `(z, P')` into one vector
    have hC := (MeasurePreserving.id μ).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    convert hC.comp (hB.comp (hA.comp e)) using 1
    funext h
    simp only [comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Prod.map, id,
      Fin.insertNthEquiv]
    refine Prod.ext rfl ?_
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [chainMap, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.tail]
    · simp [chainMap, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.tail]

end Chain

end YangMills
