/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# The cluster of a Wilson loop, and factorisation of expansion terms

Fix a set `S` of active plaquettes and the links `A` of a Wilson loop. `clusterLinks S A` is the
smallest set of links that contains `A` and, whenever an active plaquette touches it, contains
all of that plaquette's links. Active plaquettes split into those touching the cluster and those
not touching it, and the expansion term factorises (`integral_term_factor`). Combined with a
centre twist (`integral_term_eq_zero_of_twist`), a term vanishes unless the twist changes some
plaquette in the loop's own cluster.
-/
import YangMills.Twist

namespace YangMills

open MeasureTheory Measure Set Function Matrix

variable {N : ℕ} {E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]

/-- `B` contains `A` and is closed under adding the links of active plaquettes touching it. -/
def ClusterClosed (supp : P → Finset E) (S : Finset P) (A B : Finset E) : Prop :=
  A ⊆ B ∧ ∀ p ∈ S, (supp p ∩ B).Nonempty → supp p ⊆ B

/-- The cluster of `A`: the intersection of all closed sets containing it. -/
noncomputable def clusterLinks (supp : P → Finset E) (S : Finset P) (A : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∀ B : Finset E, ClusterClosed supp S A B → e ∈ B

omit [Fintype P] [DecidableEq P] in
theorem mem_clusterLinks {supp : P → Finset E} {S : Finset P} {A : Finset E} {e : E} :
    e ∈ clusterLinks supp S A ↔ ∀ B : Finset E, ClusterClosed supp S A B → e ∈ B := by
  classical
  unfold clusterLinks
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem clusterLinks_closed (supp : P → Finset E) (S : Finset P) (A : Finset E) :
    ClusterClosed supp S A (clusterLinks supp S A) := by
  refine ⟨fun e he => mem_clusterLinks.mpr fun B hB => hB.1 he, fun p hp hne e he => ?_⟩
  refine mem_clusterLinks.mpr fun B hB => ?_
  have hsub : clusterLinks supp S A ⊆ B := fun e' he' => mem_clusterLinks.mp he' B hB
  obtain ⟨e₀, he₀⟩ := hne
  have : (supp p ∩ B).Nonempty :=
    ⟨e₀, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he₀).1, hsub (Finset.mem_inter.mp he₀).2⟩⟩
  exact hB.2 p hp this he

theorem evalG_congr {G ι : Type*} [Group G] (ℓ : List (G ⊕ ι)) {P Q : ι → G}
    (h : ∀ j ∈ varsG ℓ, P j = Q j) : evalG ℓ P = evalG ℓ Q := by
  induction ℓ with
  | nil => rfl
  | cons a ℓ ih =>
    rcases a with g | j
    · simp only [evalG_cons, varsG_cons_inl] at h ⊢
      rw [ih h]; rfl
    · simp only [evalG_cons, varsG_cons_inr, List.mem_cons] at h ⊢
      rw [ih fun k hk => h k (Or.inr hk), Sum.elim_inr, Sum.elim_inr, h j (Or.inl rfl)]

omit [Fintype E] [DecidableEq E] in
theorem obs_congr (ℓ : List (SU N ⊕ E)) (o : E → Bool) {U V : E → SU N}
    (h : ∀ e ∈ varsG ℓ, U e = V e) : obs ℓ o U = obs ℓ o V := by
  unfold obs
  rw [evalG_congr ℓ fun e he => by rw [h e he]]

/-- **Factorisation of an expansion term** into the loop's cluster and the rest. -/
theorem integral_term_factor (ℓ : List (SU N ⊕ E)) (o : E → Bool) (supp : P → Finset E)
    (g : P → (E → SU N) → ℝ)
    (hloc : ∀ p U V, (∀ e ∈ supp p, U e = V e) → g p U = g p V) (S : Finset P) :
    let C := clusterLinks supp S (varsG ℓ).toFinset
    ∫ U, obs ℓ o U * ((∏ p ∈ S, g p U : ℝ) : ℂ) ∂(Measure.pi fun _ : E => haarSU N) =
      (∫ U, obs ℓ o U * ((∏ p ∈ S.filter (fun p => (supp p ∩ C).Nonempty), g p U : ℝ) : ℂ)
          ∂(Measure.pi fun _ : E => haarSU N)) *
        ∫ U, ((∏ p ∈ S.filter (fun p => ¬ (supp p ∩ C).Nonempty), g p U : ℝ) : ℂ)
          ∂(Measure.pi fun _ : E => haarSU N) := by
  intro C
  have hC := clusterLinks_closed supp S (varsG ℓ).toFinset
  rw [← integral_mul_of_local C]
  · congr 1; funext U
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => (supp p ∩ C).Nonempty)]
    push_cast; ring
  · intro U V hUV
    have h1 : obs ℓ o U = obs ℓ o V :=
      obs_congr ℓ o fun e he => hUV e (hC.1 (List.mem_toFinset.mpr he))
    have h2 : ∀ p ∈ S.filter (fun p => (supp p ∩ C).Nonempty), g p U = g p V := by
      intro p hp
      obtain ⟨hpS, hpC⟩ := Finset.mem_filter.mp hp
      exact hloc p U V fun e he => hUV e (hC.2 p hpS hpC he)
    rw [h1, Finset.prod_congr rfl h2]
  · intro U V hUV
    have h2 : ∀ p ∈ S.filter (fun p => ¬ (supp p ∩ C).Nonempty), g p U = g p V := by
      intro p hp
      obtain ⟨-, hpC⟩ := Finset.mem_filter.mp hp
      refine hloc p U V fun e he => hUV e fun heC => hpC ⟨e, Finset.mem_inter.mpr ⟨he, heC⟩⟩
    rw [Finset.prod_congr rfl h2]

/-- **Cluster twist vanishing.** If a twist by `z` multiplies the loop by `c ≠ 1` and leaves every
active plaquette of the loop's cluster unchanged, the expansion term is zero. -/
theorem integral_term_eq_zero_of_twist (ℓ : List (SU N ⊕ E)) (o : E → Bool)
    (supp : P → Finset E) (g : P → (E → SU N) → ℝ) (hgc : ∀ p, Continuous (g p))
    (hloc : ∀ p U V, (∀ e ∈ supp p, U e = V e) → g p U = g p V) (S : Finset P)
    (z : SU N) (T : Finset E) {c : ℂ} (hc : c ≠ 1)
    (hobs : ∀ U, obs ℓ o (twist z T U) = c * obs ℓ o U)
    (hinv : ∀ p ∈ S.filter (fun p => (supp p ∩ clusterLinks supp S (varsG ℓ).toFinset).Nonempty),
      ∀ U, g p (twist z T U) = g p U) :
    ∫ U, obs ℓ o U * ((∏ p ∈ S, g p U : ℝ) : ℂ) ∂(Measure.pi fun _ : E => haarSU N) = 0 := by
  rw [integral_term_factor ℓ o supp g hloc S]
  refine mul_eq_zero_of_left ?_ _
  refine integral_eq_zero_of_twist z T ((continuous_obs ℓ o).mul
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun p _ => hgc p))) hc fun U => ?_
  rw [hobs, Finset.prod_congr rfl fun p hp => hinv p hp U, mul_assoc]

end YangMills
