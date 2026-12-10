/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Area law from a cut condition (abstract lattice, any dimension)

Expand `∏_p (1 + g_p)` over active sets `S`. The term of `S` vanishes whenever the polymer of `S`
(its plaquettes touching the loop's cluster) admits a centre twist that multiplies the loop by
`c ≠ 1` and changes no polymer plaquette. If that happens for every polymer with fewer than `n`
plaquettes (`hcut`), only polymers with at least `n` plaquettes survive, and each surviving
polymer grows from the loop's links. The counting of `Animals.lean` then gives the bound
`|⟨W⟩| ≤ N · (q / w)^n · K^{|W|}`, with no dependence on the volume. When `n` is the area enclosed
by the loop, this is an area law.
-/
import YangMills.Animals
import YangMills.StrongCoupling

namespace YangMills

open MeasureTheory Measure Set Function Matrix

set_option linter.unusedSectionVars false

variable {N : ℕ} {E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]

open Classical in
/-- **Expansion bound with a cut condition.** -/
theorem area_law_bound (ℓ : List (SU N ⊕ E)) (o : E → Bool) (supp : P → Finset E)
    (g : P → (E → SU N) → ℝ) (hgc : ∀ p, Continuous (g p)) {G : ℝ} (hG : 0 ≤ G)
    (hg0 : ∀ p U, 0 ≤ g p U) (hgG : ∀ p U, g p U ≤ G)
    (hloc : ∀ p U V, (∀ e ∈ supp p, U e = V e) → g p U = g p V) (n : ℕ)
    (hcut : ∀ S : Finset P, (polymer supp S (varsG ℓ).toFinset).card < n →
      ∃ (z : SU N) (T : Finset E) (c : ℂ), c ≠ 1 ∧
        (∀ U, obs ℓ o (twist z T U) = c * obs ℓ o U) ∧
        ∀ p ∈ polymer supp S (varsG ℓ).toFinset, ∀ U, g p (twist z T U) = g p U) :
    ‖∫ U, obs ℓ o U * ((∏ p, (1 + g p U) : ℝ) : ℂ) ∂(Measure.pi fun _ : E => haarSU N)‖ ≤
      N * (∑ Γ ∈ (Finset.univ : Finset P).powerset with
            Grows supp (varsG ℓ).toFinset Γ ∧ n ≤ Γ.card, (G / (1 + G)) ^ Γ.card) *
        ∫ U, ∏ p, (1 + g p U) ∂(Measure.pi fun _ : E => haarSU N) := by
  set μE := Measure.pi fun _ : E => haarSU N with hμE
  set A := (varsG ℓ).toFinset with hA
  set q := G / (1 + G) with hq
  set Tset := (Finset.univ : Finset P).powerset.filter fun Γ => Grows supp A Γ ∧ n ≤ Γ.card
  set gS : Finset P → (E → SU N) → ℝ := fun S U => ∏ p ∈ S, g p U with hgS
  have hgSc : ∀ S, Continuous (gS S) := fun S => continuous_finsetProd _ fun p _ => hgc p
  have hgS0 : ∀ S U, 0 ≤ gS S U := fun S U => Finset.prod_nonneg fun p _ => hg0 p U
  have hreal : ∀ {F : (E → SU N) → ℝ}, Continuous F → Integrable F μE := fun hF =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set big : Finset P → Prop := fun S => n ≤ (polymer supp S A).card with hbig
  have hexp : ∀ U, ((∏ p, (1 + g p U) : ℝ) : ℂ) =
      ∑ S ∈ (Finset.univ : Finset P).powerset, ((gS S U : ℝ) : ℂ) := fun U => by
    rw [Finset.prod_one_add, Complex.ofReal_sum]
  have hstep1 : ∫ U, obs ℓ o U * ((∏ p, (1 + g p U) : ℝ) : ℂ) ∂μE =
      ∑ S ∈ (Finset.univ : Finset P).powerset, ∫ U, obs ℓ o U * ((gS S U : ℝ) : ℂ) ∂μE := by
    simp only [hexp, Finset.mul_sum]
    exact integral_finsetSum _ fun S _ => integrable_of_continuous_pi
      ((continuous_obs ℓ o).mul (Complex.continuous_ofReal.comp (hgSc S)))
  have hterm : ∀ S, ‖∫ U, obs ℓ o U * ((gS S U : ℝ) : ℂ) ∂μE‖ ≤
      if big S then N * ∫ U, gS S U ∂μE else 0 := by
    intro S
    by_cases hS : big S
    · rw [if_pos hS, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hreal (continuous_const.mul (hgSc S)))
        (ae_of_all _ fun U => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hgS0 S U)]
      exact mul_le_mul_of_nonneg_right (norm_obs_le ℓ o U) (hgS0 S U)
    · rw [if_neg hS]
      obtain ⟨z, T, c, hc, hobs, hinv⟩ := hcut S (not_le.mp hS)
      rw [integral_term_eq_zero_of_twist ℓ o supp g hgc hloc S z T hc hobs
        (fun p hp U => hinv p (mem_polymer.mpr (Finset.mem_filter.mp hp)) U), norm_zero]
  have hpt : ∀ U, (∑ S ∈ (Finset.univ : Finset P).powerset, if big S then gS S U else 0) ≤
      (∑ Γ ∈ Tset, q ^ Γ.card) * ∏ p, (1 + g p U) := by
    intro U
    calc (∑ S ∈ (Finset.univ : Finset P).powerset, if big S then gS S U else 0)
        ≤ ∑ S ∈ (Finset.univ : Finset P).powerset, ∑ Γ ∈ Tset,
            if Γ ⊆ S then gS S U else 0 := by
          refine Finset.sum_le_sum fun S _ => ?_
          split_ifs with hS
          · have hmem : polymer supp S A ∈ Tset := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), grows_polymer supp S A, hS⟩
            calc gS S U = if polymer supp S A ⊆ S then gS S U else 0 := by
                  rw [if_pos (polymer_subset supp S A)]
              _ ≤ _ := Finset.single_le_sum (f := fun Γ => if Γ ⊆ S then gS S U else 0)
                    (fun Γ _ => by split_ifs <;> simp [hgS0]) hmem
          · exact Finset.sum_nonneg fun Γ _ => by split_ifs <;> simp [hgS0]
      _ = ∑ Γ ∈ Tset, ∑ S ∈ (Finset.univ : Finset P).powerset.filter (Γ ⊆ ·), gS S U := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Γ _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ Γ ∈ Tset, ∏ p, (if p ∈ Γ then g p U else 1 + g p U) :=
          Finset.sum_congr rfl fun Γ _ => sum_supset_prod _ _
      _ ≤ ∑ Γ ∈ Tset, q ^ Γ.card * ∏ p, (1 + g p U) :=
          Finset.sum_le_sum fun Γ _ => prod_ite_le _ _ hG (fun p => hg0 p U) (fun p => hgG p U)
      _ = _ := by rw [Finset.sum_mul]
  have hwc : Continuous fun U => ∏ p, (1 + g p U) :=
    continuous_finsetProd _ fun p _ => continuous_const.add (hgc p)
  have hHc : Continuous fun U =>
      ∑ S ∈ (Finset.univ : Finset P).powerset, if big S then gS S U else 0 :=
    continuous_finsetSum _ fun S _ => by split_ifs; exacts [hgSc S, continuous_const]
  calc ‖∫ U, obs ℓ o U * ((∏ p, (1 + g p U) : ℝ) : ℂ) ∂μE‖
      ≤ ∑ S ∈ (Finset.univ : Finset P).powerset, ‖∫ U, obs ℓ o U * ((gS S U : ℝ) : ℂ) ∂μE‖ := by
        rw [hstep1]; exact norm_sum_le _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset P).powerset, if big S then N * ∫ U, gS S U ∂μE else 0 :=
        Finset.sum_le_sum fun S _ => hterm S
    _ = N * ∫ U, (∑ S ∈ (Finset.univ : Finset P).powerset,
          if big S then gS S U else 0) ∂μE := by
        rw [integral_finsetSum _ fun S _ => by
          split_ifs; exacts [hreal (hgSc S), integrable_zero _ _ _]]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs <;> simp
    _ ≤ N * ∫ U, (∑ Γ ∈ Tset, q ^ Γ.card) * ∏ p, (1 + g p U) ∂μE := by
        have hc2 : Continuous fun U => (∑ Γ ∈ Tset, q ^ Γ.card) * ∏ p, (1 + g p U) :=
          continuous_const.mul hwc
        exact mul_le_mul_of_nonneg_left (integral_mono (hreal hHc) (hreal hc2) hpt)
          (Nat.cast_nonneg _)
    _ = _ := by rw [integral_const_mul, mul_assoc]

end YangMills
