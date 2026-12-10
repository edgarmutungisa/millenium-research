/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Counting clusters that grow from a set of links

This file is the combinatorial engine behind area laws in any dimension. Plaquettes `P` touch
links `E` through `supp : P → Finset E`. A set of plaquettes `Γ` *grows from* a set of links `X`
if every plaquette of `Γ` touches the cluster of `X` built from `Γ` (`clusterLinks`). Such sets
are the "polymers" of a strong-coupling expansion.

Main result (`growSum_le`): if every plaquette has at most `s + 1` links, every link lies in at most
`D` plaquettes, and `(1 + w K^s)^D ≤ K` with `K ≥ 1`, then
`∑_{Γ grows from X} w^{|Γ|} ≤ K^{|X|}`.
The bound does not depend on the number of plaquettes, so it is uniform in the lattice volume.

The proof is an induction that removes one link `e` of `X` at a time: the plaquettes of `Γ`
containing `e` are chosen freely (at most `D` of them), their links are added to `X`, and the
rest of `Γ` grows from the new set. This is the mechanism of the Kotecký–Preiss criterion
(Kotecký and Preiss, Commun. Math. Phys. 103 (1986) 491–498), written for this setting.
-/
import YangMills.Cluster

namespace YangMills

open Finset

set_option linter.unusedSectionVars false

variable {E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]

omit [Fintype P] [DecidableEq P] in
theorem clusterLinks_subset {supp : P → Finset E} {S : Finset P} {A B : Finset E}
    (hB : ClusterClosed supp S A B) : clusterLinks supp S A ⊆ B :=
  fun _ he => mem_clusterLinks.mp he B hB

/-- The links touched by a set of plaquettes. -/
def linksOf (supp : P → Finset E) (Q : Finset P) : Finset E := Q.biUnion supp

omit [Fintype E] [Fintype P] [DecidableEq P] in
theorem card_linksOf_le (supp : P → Finset E) {s : ℕ} (hs : ∀ p, (supp p).card ≤ s)
    (Q : Finset P) : (linksOf supp Q).card ≤ s * Q.card := by
  unfold linksOf
  calc (Q.biUnion supp).card ≤ ∑ p ∈ Q, (supp p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ Q, s := sum_le_sum fun p _ => hs p
    _ = s * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]

omit [Fintype E] [Fintype P] [DecidableEq P] in
/-- Links of plaquettes that all contain `e`, other than `e` itself: at most `s` per plaquette
when every plaquette has at most `s + 1` links. -/
theorem card_linksOf_erase_le (supp : P → Finset E) {s : ℕ} (hs : ∀ p, (supp p).card ≤ s + 1)
    {e : E} (Q : Finset P) (hQ : ∀ p ∈ Q, e ∈ supp p) :
    ((linksOf supp Q).erase e).card ≤ s * Q.card := by
  have hsub : (linksOf supp Q).erase e ⊆ Q.biUnion fun p => (supp p).erase e := by
    intro x hx
    obtain ⟨hxe, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_erase.mpr ⟨hxe, hxp⟩⟩
  calc ((linksOf supp Q).erase e).card ≤ (Q.biUnion fun p => (supp p).erase e).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Q, ((supp p).erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Q, s := Finset.sum_le_sum fun p hp => by
        rw [Finset.card_erase_of_mem (hQ p hp)]; have := hs p; omega
    _ = s * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `Γ` grows from `X`: every plaquette of `Γ` touches the cluster of `X` under `Γ`. -/
def Grows (supp : P → Finset E) (X : Finset E) (Γ : Finset P) : Prop :=
  ∀ p ∈ Γ, (supp p ∩ clusterLinks supp Γ X).Nonempty

omit [Fintype P] [DecidableEq P] in
/-- Nothing grows from the empty set. -/
theorem grows_empty {supp : P → Finset E} {Γ : Finset P} (h : Grows supp ∅ Γ) : Γ = ∅ := by
  have hcl : ClusterClosed supp Γ ∅ ∅ :=
    ⟨Finset.empty_subset _, fun p _ hne => by
      obtain ⟨x, hx⟩ := hne
      exact absurd (Finset.mem_inter.mp hx).2 (Finset.notMem_empty x)⟩
  have hsub := clusterLinks_subset hcl
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨x, hx⟩ := h p hp
  exact Finset.notMem_empty x (hsub (Finset.mem_inter.mp hx).2)

/-- **One step of the induction.** Remove a link `e` of `X`. The plaquettes of `Γ` that avoid `e`
grow from the rest of `X` together with the links of the plaquettes of `Γ` that contain `e`. -/
theorem grows_step {supp : P → Finset E} {X : Finset E} {Γ : Finset P} {e : E} (he : e ∈ X)
    (h : Grows supp X Γ) :
    Grows supp (X.erase e ∪ (linksOf supp (Γ.filter fun p => e ∈ supp p)).erase e)
      (Γ.filter fun p => e ∉ supp p) := by
  set Q := Γ.filter fun p => e ∈ supp p
  set Γ' := Γ.filter fun p => e ∉ supp p
  set X' := X.erase e ∪ (linksOf supp Q).erase e
  set C' := clusterLinks supp Γ' X'
  have hC' := clusterLinks_closed supp Γ' X'
  have hQ : (linksOf supp Q).erase e ⊆ C' := fun x hx => hC'.1 (Finset.mem_union_right _ hx)
  have hB : ClusterClosed supp Γ X (insert e C') := by
    refine ⟨fun x hx => ?_, fun p hp hne => ?_⟩
    · by_cases hxe : x = e
      · rw [hxe]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (hC'.1 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxe, hx⟩)))
    · by_cases hpe : e ∈ supp p
      · have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨hp, hpe⟩
        intro x hx
        by_cases hxe : x = e
        · rw [hxe]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (hQ (Finset.mem_erase.mpr ⟨hxe, Finset.mem_biUnion.mpr ⟨p, hpQ, hx⟩⟩))
      · have hpΓ' : p ∈ Γ' := Finset.mem_filter.mpr ⟨hp, hpe⟩
        obtain ⟨f, hf⟩ := hne
        obtain ⟨hfp, hfB⟩ := Finset.mem_inter.mp hf
        have hfe : f ≠ e := fun hfe => hpe (hfe ▸ hfp)
        have hfC : f ∈ C' := (Finset.mem_insert.mp hfB).resolve_left hfe
        exact (hC'.2 p hpΓ' ⟨f, Finset.mem_inter.mpr ⟨hfp, hfC⟩⟩).trans
          (Finset.subset_insert _ _)
  have hsub := clusterLinks_subset hB
  intro p hp
  obtain ⟨hpΓ, hpe⟩ := Finset.mem_filter.mp hp
  obtain ⟨f, hf⟩ := h p hpΓ
  obtain ⟨hfp, hfC⟩ := Finset.mem_inter.mp hf
  have hfe : f ≠ e := fun hfe => hpe (hfe ▸ hfp)
  exact ⟨f, Finset.mem_inter.mpr ⟨hfp, (Finset.mem_insert.mp (hsub hfC)).resolve_left hfe⟩⟩

open Classical in
/-- The weighted number of plaquette sets inside `R` that grow from `X`. -/
noncomputable def growSum (supp : P → Finset E) (w : ℝ) (X : Finset E) (R : Finset P) : ℝ :=
  ∑ Γ ∈ R.powerset.filter (Grows supp X), w ^ Γ.card

theorem growSum_empty (supp : P → Finset E) (w : ℝ) (R : Finset P) :
    growSum supp w ∅ R = 1 := by
  classical
  unfold growSum
  have : R.powerset.filter (Grows supp ∅) = {∅} := by
    ext Γ
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun h => grows_empty h.2, fun h => ⟨h ▸ Finset.empty_subset _, ?_⟩⟩
    subst h; intro p hp; exact absurd hp (Finset.notMem_empty p)
  rw [this, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- **The recursion.** -/
theorem growSum_le_rec (supp : P → Finset E) {w : ℝ} (hw : 0 ≤ w) {X : Finset E}
    (R : Finset P) {e : E} (he : e ∈ X) :
    growSum supp w X R ≤
      ∑ Q ∈ (R.filter fun p => e ∈ supp p).powerset,
        w ^ Q.card * growSum supp w (X.erase e ∪ (linksOf supp Q).erase e)
          (R.filter fun p => e ∉ supp p) := by
  classical
  unfold growSum
  set S := R.powerset.filter (Grows supp X)
  have hmaps : ∀ Γ ∈ S, Γ.filter (fun p => e ∈ supp p) ∈ (R.filter fun p => e ∈ supp p).powerset :=
    fun Γ hΓ => Finset.mem_powerset.mpr
      (Finset.filter_subset_filter _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun Q _ => ?_
  set fib := S.filter fun Γ => Γ.filter (fun p => e ∈ supp p) = Q
  have hsplit : ∀ Γ ∈ fib, w ^ Γ.card = w ^ Q.card * w ^ (Γ.filter fun p => e ∉ supp p).card := by
    intro Γ hΓ
    rw [← (Finset.mem_filter.mp hΓ).2, ← pow_add,
      Finset.card_filter_add_card_filter_not]
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw _)
  have hinj : Set.InjOn (fun Γ : Finset P => Γ.filter fun p => e ∉ supp p) fib := by
    intro Γ₁ h₁ Γ₂ h₂ h12
    have e1 := (Finset.mem_filter.mp h₁).2
    have e2 := (Finset.mem_filter.mp h₂).2
    rw [← Finset.filter_union_filter_not_eq (fun p => e ∈ supp p) Γ₁,
      ← Finset.filter_union_filter_not_eq (fun p => e ∈ supp p) Γ₂, e1, e2]
    exact congrArg (Q ∪ ·) h12
  rw [← Finset.sum_image (f := fun Γ' : Finset P => w ^ Γ'.card) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hw _
  intro Γ' hΓ'
  obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.mp hΓ'
  obtain ⟨hΓS, hΓQ⟩ := Finset.mem_filter.mp hΓ
  obtain ⟨hΓR, hgrow⟩ := Finset.mem_filter.mp hΓS
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.filter_subset_filter _ (Finset.mem_powerset.mp hΓR)), ?_⟩
  have := grows_step he hgrow
  rw [hΓQ] at this
  exact this

/-- **Uniform cluster bound.** If each plaquette has at most `s + 1` links, each link lies in at most
`D` plaquettes of `R`-type sets (`hD`), and `(1 + w K^s)^D ≤ K` with `K ≥ 1`, then the weighted
number of plaquette sets growing from `X` is at most `K^{|X|}`. -/
theorem growSum_le (supp : P → Finset E) {w K : ℝ} {s D : ℕ} (hw : 0 ≤ w) (hK : 1 ≤ K)
    (hs : ∀ p, (supp p).card ≤ s + 1)
    (hD : ∀ (e : E) (R : Finset P), (R.filter fun p => e ∈ supp p).card ≤ D)
    (hKw : (1 + w * K ^ s) ^ D ≤ K) (X : Finset E) (R : Finset P) :
    growSum supp w X R ≤ K ^ X.card := by
  suffices H : ∀ n, ∀ X : Finset E, ∀ R : Finset P, X.card + (s + 1) * R.card ≤ n →
      growSum supp w X R ≤ K ^ X.card from H _ X R le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X R hn
  rcases X.eq_empty_or_nonempty with hX | ⟨e, he⟩
  · rw [hX, growSum_empty, Finset.card_empty, pow_zero]
  set Re := R.filter fun p => e ∈ supp p
  set Rn := R.filter fun p => e ∉ supp p
  have hXe : (X.erase e).card + 1 = X.card := Finset.card_erase_add_one he
  have hRR : Re.card + Rn.card = R.card := Finset.card_filter_add_card_filter_not _
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hstep : ∀ Q ∈ Re.powerset,
      w ^ Q.card * growSum supp w (X.erase e ∪ (linksOf supp Q).erase e) Rn ≤
        K ^ (X.erase e).card * (w * K ^ s) ^ Q.card := by
    intro Q hQ
    have hQc : Q.card ≤ Re.card := Finset.card_le_card (Finset.mem_powerset.mp hQ)
    have hQe : ∀ p ∈ Q, e ∈ supp p := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hQ hp)).2
    have hX'c : (X.erase e ∪ (linksOf supp Q).erase e).card ≤ (X.erase e).card + s * Q.card :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (card_linksOf_erase_le supp hs Q hQe) _)
    have hsQ : s * Q.card ≤ s * Re.card := Nat.mul_le_mul_left _ hQc
    have hlt : (X.erase e ∪ (linksOf supp Q).erase e).card + (s + 1) * Rn.card < n := by
      have : (X.erase e).card + s * Q.card + (s + 1) * Rn.card < X.card + (s + 1) * R.card := by
        rw [← hXe, ← hRR]; nlinarith
      omega
    have hrec := ih _ hlt _ _ le_rfl
    calc w ^ Q.card * growSum supp w (X.erase e ∪ (linksOf supp Q).erase e) Rn
        ≤ w ^ Q.card * K ^ ((X.erase e).card + s * Q.card) :=
          mul_le_mul_of_nonneg_left (hrec.trans (pow_le_pow_right₀ hK hX'c)) (pow_nonneg hw _)
      _ = K ^ (X.erase e).card * (w * K ^ s) ^ Q.card := by
          rw [pow_add, mul_pow, ← pow_mul]; ring
  calc growSum supp w X R
      ≤ ∑ Q ∈ Re.powerset, w ^ Q.card *
          growSum supp w (X.erase e ∪ (linksOf supp Q).erase e) Rn :=
        growSum_le_rec supp hw R he
    _ ≤ ∑ Q ∈ Re.powerset, K ^ (X.erase e).card * (w * K ^ s) ^ Q.card := Finset.sum_le_sum hstep
    _ = K ^ (X.erase e).card * (1 + w * K ^ s) ^ Re.card := by
        rw [← Finset.mul_sum, add_comm (1 : ℝ), ← Finset.sum_pow_mul_eq_add_pow]
        simp only [one_pow, mul_one]
    _ ≤ K ^ (X.erase e).card * (1 + w * K ^ s) ^ D := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ (hD e R)) (pow_nonneg hK0 _)
        have : 0 ≤ w * K ^ s := mul_nonneg hw (pow_nonneg hK0 _)
        linarith
    _ ≤ K ^ (X.erase e).card * K := mul_le_mul_of_nonneg_left hKw (pow_nonneg hK0 _)
    _ = K ^ X.card := by rw [← pow_succ, hXe]

open Classical in
/-- **Large clusters are rare.** For `0 ≤ q ≤ w`, the `q`-weighted number of sets growing from
`X` with at least `n` plaquettes is at most `(q/w)^n K^{|X|}`. -/
theorem growSum_tail_le (supp : P → Finset E) {q w K : ℝ} {s D : ℕ} (hq : 0 ≤ q) (hqw : q ≤ w)
    (hK : 1 ≤ K) (hs : ∀ p, (supp p).card ≤ s + 1)
    (hD : ∀ (e : E) (R : Finset P), (R.filter fun p => e ∈ supp p).card ≤ D)
    (hKw : (1 + w * K ^ s) ^ D ≤ K) (X : Finset E) (R : Finset P) (n : ℕ) :
    ∑ Γ ∈ R.powerset with Grows supp X Γ ∧ n ≤ Γ.card, q ^ Γ.card ≤ (q / w) ^ n * K ^ X.card := by
  classical
  have hw : 0 < w ∨ w = 0 := (le_trans hq hqw).lt_or_eq'
  rcases hw with hw | hw
  · have hr0 : 0 ≤ q / w := div_nonneg hq hw.le
    have hr1 : q / w ≤ 1 := (div_le_one hw).mpr hqw
    calc ∑ Γ ∈ R.powerset with Grows supp X Γ ∧ n ≤ Γ.card, q ^ Γ.card
        ≤ ∑ Γ ∈ R.powerset with Grows supp X Γ ∧ n ≤ Γ.card, (q / w) ^ n * w ^ Γ.card := by
          refine Finset.sum_le_sum fun Γ hΓ => ?_
          have hn := (Finset.mem_filter.mp hΓ).2.2
          calc q ^ Γ.card = (q / w) ^ Γ.card * w ^ Γ.card := by
                rw [← mul_pow, div_mul_cancel₀ _ hw.ne']
            _ ≤ (q / w) ^ n * w ^ Γ.card :=
                mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hn) (pow_nonneg hw.le _)
      _ = (q / w) ^ n * ∑ Γ ∈ R.powerset with Grows supp X Γ ∧ n ≤ Γ.card, w ^ Γ.card := by
          rw [Finset.mul_sum]
      _ ≤ (q / w) ^ n * growSum supp w X R := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
          unfold growSum
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hw.le _
          intro Γ hΓ
          obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hΓ
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
      _ ≤ (q / w) ^ n * K ^ X.card :=
          mul_le_mul_of_nonneg_left (growSum_le supp hw.le hK hs hD hKw X R) (pow_nonneg hr0 _)
  · -- `w = 0` forces `q = 0`; only the empty set has positive weight.
    have hq0 : q = 0 := le_antisymm (hw ▸ hqw) hq
    subst hq0; subst hw
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [pow_zero, one_mul, div_zero]
      calc ∑ Γ ∈ R.powerset with Grows supp X Γ ∧ 0 ≤ Γ.card, (0 : ℝ) ^ Γ.card
          ≤ growSum supp 0 X R := by
            unfold growSum
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg le_rfl _
            intro Γ hΓ
            obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hΓ
            exact Finset.mem_filter.mpr ⟨h1, h2⟩
        _ ≤ K ^ X.card := growSum_le supp le_rfl hK hs hD hKw X R
    · rw [Finset.sum_eq_zero fun Γ hΓ => ?_]
      · rw [zero_div, zero_pow hn.ne', zero_mul]
      · have := (Finset.mem_filter.mp hΓ).2.2
        exact zero_pow (by omega)

/-- The polymer of an active set `S`: its plaquettes touching the loop's cluster. -/
noncomputable def polymer (supp : P → Finset E) (S : Finset P) (A : Finset E) : Finset P := by
  classical
  exact S.filter fun p => (supp p ∩ clusterLinks supp S A).Nonempty

theorem polymer_subset (supp : P → Finset E) (S : Finset P) (A : Finset E) :
    polymer supp S A ⊆ S := by
  classical
  unfold polymer; exact Finset.filter_subset _ _

theorem mem_polymer {supp : P → Finset E} {S : Finset P} {A : Finset E} {p : P} :
    p ∈ polymer supp S A ↔ p ∈ S ∧ (supp p ∩ clusterLinks supp S A).Nonempty := by
  classical
  unfold polymer; exact Finset.mem_filter

/-- The polymer has the same cluster as the whole active set. -/
theorem clusterLinks_polymer (supp : P → Finset E) (S : Finset P) (A : Finset E) :
    clusterLinks supp (polymer supp S A) A = clusterLinks supp S A := by
  have hS := clusterLinks_closed supp S A
  have hP := clusterLinks_closed supp (polymer supp S A) A
  have h1 : clusterLinks supp (polymer supp S A) A ⊆ clusterLinks supp S A :=
    clusterLinks_subset ⟨hS.1, fun p hp hne => hS.2 p (polymer_subset supp S A hp) hne⟩
  refine le_antisymm h1 (clusterLinks_subset ⟨hP.1, fun p hp hne => ?_⟩)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxp, hxC⟩ := Finset.mem_inter.mp hx
  exact hP.2 p (mem_polymer.mpr ⟨hp, ⟨x, Finset.mem_inter.mpr ⟨hxp, h1 hxC⟩⟩⟩) ⟨x, hx⟩

/-- Every polymer grows from the loop's links. -/
theorem grows_polymer (supp : P → Finset E) (S : Finset P) (A : Finset E) :
    Grows supp A (polymer supp S A) := by
  intro p hp
  rw [clusterLinks_polymer]
  exact (mem_polymer.mp hp).2

end YangMills
