/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Area law for rectangular Wilson loops on the periodic lattice, any dimension `≥ 2`

Lattice `(ℤ/L)^(d+2)`, gauge group SU(N), `N ≥ 2`. Let `W` be an `a × b` rectangle in the plane
of directions `0` and `1`, with lower corner at any site `x0` (`a < L`, `1 ≤ b < L`), and
`q = 1 - exp(-2|β|)`. We prove `‖E[tr W]‖ ≤ N · K^{2(a+b)} · (q / w)^{a · min(b, L - b)}` for any
`K ≥ 1` and `w` with `(1 + w K^3)^{2(d+1)} ≤ K` and `q ≤ w`. In 4D, `K = 3/2`, `w = 1/49`.

The proof (`Animals.lean`, `AreaLawAbstract.lean`) keeps only expansion terms whose polymer
cannot be "cut" by a centre twist. The cut used here twists, in one column `i` of the rectangle,
the direction-0 links whose row lies in a window `(y, y']` with `y` inside the rectangle and `y'`
outside, at every value of the remaining coordinates. The loop picks up a factor `ω`, and only
plaquettes of the `(0,1)` plane in column `i`, rows `y` and `y'`, change. So a surviving polymer
fills, in every column, all inside rows or all outside rows: it has at least `a · min(b, L - b)`
plaquettes.
-/
import YangMills.AreaLawAbstract
import YangMills.StrongCouplingTorus

namespace YangMills

open MeasureTheory Measure Set Function Matrix

set_option linter.unusedSectionVars false

variable {N : ℕ}

section Words

variable {E : Type*} [DecidableEq E]

/-- The net number of times a word passes through the twisted links, counted with orientation. -/
def twCount (T : Finset E) (o : E → Bool) (ℓ : List (SU N ⊕ E)) : ℤ :=
  ((varsG ℓ).map fun e => if e ∈ T then (if o e then 1 else -1) else 0).sum

/-- A central twist pulls out of a word as a power. -/
theorem evalG_twist (z : SU N) (hz : ∀ g, Commute z g) (T : Finset E) (o : E → Bool)
    (U : E → SU N) (ℓ : List (SU N ⊕ E)) :
    evalG ℓ (fun e => orient o e (twist z T U e)) =
      z ^ twCount T o ℓ * evalG ℓ (fun e => orient o e (U e)) := by
  induction ℓ with
  | nil => simp [twCount]
  | cons a ℓ ih =>
    rcases a with g | e
    · have hc : twCount T o (Sum.inl g :: ℓ) = twCount T o ℓ := by simp [twCount]
      rw [hc, evalG_cons, evalG_cons, ih]
      simp only [Sum.elim_inl, id]
      rw [← mul_assoc, ← mul_assoc, ((hz g).zpow_left _).eq]
    · have hc : twCount T o (Sum.inr e :: ℓ) =
          (if e ∈ T then (if o e then 1 else -1) else 0) + twCount T o ℓ := by
        simp [twCount]
      have key : orient o e (twist z T U e) =
          z ^ (if e ∈ T then (if o e then (1 : ℤ) else -1) else 0) * orient o e (U e) := by
        unfold orient twist
        by_cases hT : e ∈ T <;> by_cases ho : o e = true <;> simp only [hT, ho, ↓reduceIte,
          zpow_one, _root_.zpow_neg, zpow_zero, one_mul, Bool.false_eq_true, _root_.mul_inv_rev]
        exact ((hz _).inv_left).eq.symm
      rw [hc, evalG_cons, evalG_cons, ih]
      simp only [Sum.elim_inr]
      rw [key, _root_.zpow_add]
      have hcomm := ((hz (orient o e (U e))).zpow_left (twCount T o ℓ)).eq
      calc z ^ (if e ∈ T then (if o e then (1 : ℤ) else -1) else 0) * orient o e (U e) *
            (z ^ twCount T o ℓ * evalG ℓ fun e => orient o e (U e))
          = z ^ (if e ∈ T then (if o e then (1 : ℤ) else -1) else 0) *
            (orient o e (U e) * z ^ twCount T o ℓ) * evalG ℓ (fun e => orient o e (U e)) := by
            simp only [mul_assoc]
        _ = _ := by rw [← hcomm]; simp only [mul_assoc]

end Words

/-- The centre element commutes with everything. -/
theorem centreSU_commute (hN : N ≠ 0) (g : SU N) : Commute (centreSU N hN) g := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, centreSU_coe, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

section Plaquettes

variable {d L : ℕ}

/-- A central twist leaves a plaquette unchanged when it hits both or neither of its two
`μ`-links and none of its `ν`-links. -/
theorem plaquette_twist (z : SU N) (hz : ∀ g, Commute z g) (T : Finset (Site d L × Fin d))
    (U : Site d L × Fin d → SU N) (x : Site d L) (μ ν : Fin d) (h1 : (x, ν) ∉ T)
    (h2 : (x.step μ, ν) ∉ T) (h3 : (x, μ) ∈ T ↔ (x.step ν, μ) ∈ T) :
    plaquette (curryF (twist z T U)) x μ ν = plaquette (curryF U) x μ ν := by
  unfold plaquette curryF twist
  simp only [h1, h2, ↓reduceIte]
  by_cases h : (x, μ) ∈ T
  · have h' := h3.mp h
    simp only [h, h', ↓reduceIte]
    calc z * U (x, μ) * U (x.step μ, ν) * (z * U (x.step ν, μ))⁻¹ * (U (x, ν))⁻¹
        = z * (U (x, μ) * U (x.step μ, ν) * (U (x.step ν, μ))⁻¹) * z⁻¹ * (U (x, ν))⁻¹ := by
          group
      _ = _ := by rw [(hz _).eq, mul_inv_cancel_right]
  · have h' : (x.step ν, μ) ∉ T := fun h'' => h (h3.mpr h'')
    simp only [h, h', ↓reduceIte]

end Plaquettes

section Rectangle

variable {d L : ℕ} [NeZero L]

/-- The site with coordinate `u` in direction `0`, `v` in direction `1`, and `0` elsewhere. -/
def pt (u v : ℕ) : Site (d + 2) L :=
  fun k => if k = 0 then (u : ZMod L) else if k = 1 then (v : ZMod L) else 0

theorem pt_zero (u v : ℕ) : (pt (d := d) (L := L) u v) 0 = u := by simp [pt]

theorem pt_one (u v : ℕ) : (pt (d := d) (L := L) u v) 1 = v := by
  simp [pt, Ne.symm (Fin.zero_ne_one (n := d))]

/-- The links of the `a × b` rectangle with corners `(0,0)` and `(a,b)` in the `(0,1)` plane,
in the order they are traversed: bottom, right, top (backwards), left (backwards). -/
def rectLinks (x0 : Site (d + 2) L) (a b : ℕ) : List (Site (d + 2) L × Fin (d + 2)) :=
  (List.range a).map (fun i => (x0 + pt i 0, 0)) ++
    (List.range b).map (fun j => (x0 + pt a j, 1)) ++
    (List.range a).reverse.map (fun i => (x0 + pt i b, 0)) ++
    (List.range b).reverse.map (fun j => (x0 + pt 0 j, 1))

/-- The rectangular Wilson loop as a word in the link variables. -/
def rectWord (x0 : Site (d + 2) L) (a b : ℕ) : List (SU N ⊕ (Site (d + 2) L × Fin (d + 2))) :=
  (rectLinks x0 a b).map Sum.inr

/-- Orientation: the top and left sides are traversed backwards. -/
def rectOrient (x0 : Site (d + 2) L) (b : ℕ) (e : Site (d + 2) L × Fin (d + 2)) : Bool :=
  !(decide ((e.2 = 0 ∧ (e.1 - x0) 1 = (b : ZMod L)) ∨ (e.2 = 1 ∧ (e.1 - x0) 0 = 0)))

theorem varsG_map_inr {E : Type*} (l : List E) : varsG (l.map (Sum.inr : E → SU N ⊕ E)) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [ih]

theorem length_rectLinks (x0 : Site (d + 2) L) (a b : ℕ) : (rectLinks x0 a b).length = 2 * (a + b) := by
  simp [rectLinks]; ring

/-- The cut: direction-0 links in column `i` whose row lies in the window `(y, y']`, at every
value of the other coordinates. -/
noncomputable def cutSet (x0 : Site (d + 2) L) (i y y' : ℕ) :
    Finset (Site (d + 2) L × Fin (d + 2)) := by
  classical
  exact Finset.univ.filter fun e => e.2 = 0 ∧ ((e.1 - x0) 0).val = i ∧
    y < ((e.1 - x0) 1).val ∧ ((e.1 - x0) 1).val ≤ y'

theorem mem_cutSet {x0 : Site (d + 2) L} {i y y' : ℕ} {e : Site (d + 2) L × Fin (d + 2)} :
    e ∈ cutSet x0 i y y' ↔ e.2 = 0 ∧ ((e.1 - x0) 0).val = i ∧ y < ((e.1 - x0) 1).val ∧
      ((e.1 - x0) 1).val ≤ y' := by
  classical
  unfold cutSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem sum_list_range (a : ℕ) (f : ℕ → ℤ) :
    ((List.range a).map f).sum = ∑ i ∈ Finset.range a, f i := rfl

/-- The loop crosses the cut exactly once, backwards (the top link of column `i`). -/
theorem twCount_rect (x0 : Site (d + 2) L) {a b i y y' : ℕ} (haL : a < L) (hbL : b < L) (hi : i < a) (hy : y < b)
    (hy' : b ≤ y') :
    twCount (N := N) (cutSet x0 i y y') (rectOrient x0 b) (rectWord x0 a b) = -1 := by
  classical
  unfold twCount rectWord
  rw [varsG_map_inr]
  simp only [rectLinks, List.map_append, List.map_map, List.sum_append, List.map_reverse,
    List.sum_reverse, sum_list_range]
  have hbot : ∑ x ∈ Finset.range a, ((fun e => if e ∈ cutSet x0 i y y' then
      (if rectOrient x0 b e = true then (1 : ℤ) else -1) else 0) ∘
      fun i => (x0 + pt i 0, (0 : Fin (d + 2)))) x = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [mem_cutSet, pt_one, add_sub_cancel_left]
  have hright : ∑ x ∈ Finset.range b, ((fun e => if e ∈ cutSet x0 i y y' then
      (if rectOrient x0 b e = true then (1 : ℤ) else -1) else 0) ∘
      fun j => (x0 + pt a j, (1 : Fin (d + 2)))) x = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [mem_cutSet, Ne.symm (Fin.zero_ne_one (n := d)), add_sub_cancel_left]
  have hleft : ∑ x ∈ Finset.range b, ((fun e => if e ∈ cutSet x0 i y y' then
      (if rectOrient x0 b e = true then (1 : ℤ) else -1) else 0) ∘
      fun j => (x0 + pt 0 j, (1 : Fin (d + 2)))) x = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [mem_cutSet, Ne.symm (Fin.zero_ne_one (n := d)), add_sub_cancel_left]
  have htop : ∑ x ∈ Finset.range a, ((fun e => if e ∈ cutSet x0 i y y' then
      (if rectOrient x0 b e = true then (1 : ℤ) else -1) else 0) ∘
      fun i => (x0 + pt i b, (0 : Fin (d + 2)))) x = -1 := by
    have hpt : ∀ x ∈ Finset.range a, ((fun e => if e ∈ cutSet x0 i y y' then
        (if rectOrient x0 b e = true then (1 : ℤ) else -1) else 0) ∘
        fun i => (x0 + pt i b, (0 : Fin (d + 2)))) x = if x = i then -1 else 0 := by
      intro x hx
      have hxL : x < L := lt_trans (Finset.mem_range.mp hx) haL
      simp only [Function.comp, mem_cutSet, add_sub_cancel_left, pt_zero, pt_one, ZMod.val_cast_of_lt hxL,
        ZMod.val_cast_of_lt hbL, rectOrient]
      by_cases hxi : x = i <;> simp [hxi, hy, hy']
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' (Finset.range a) i, if_pos (Finset.mem_range.mpr hi)]
  rw [hbot, hright, htop, hleft]; norm_num

/-- **The loop under the cut twist** picks up the factor `ω = exp(2πi/N)`. -/
theorem obs_rect_twist (hN : N ≠ 0) (x0 : Site (d + 2) L) {a b i y y' : ℕ} (haL : a < L) (hbL : b < L) (hi : i < a)
    (hy : y < b) (hy' : b ≤ y') (U : Site (d + 2) L × Fin (d + 2) → SU N) :
    obs (rectWord x0 a b) (rectOrient x0 b) (twist (centreSU N hN)⁻¹ (cutSet x0 i y y') U) =
      rootOfUnity N * obs (rectWord x0 a b) (rectOrient x0 b) U := by
  unfold obs
  rw [evalG_twist _ (fun g => (centreSU_commute hN g).inv_left), twCount_rect x0 haL hbL hi hy hy',
    _root_.zpow_neg_one, inv_inv]
  rw [Submonoid.coe_mul, centreSU_coe, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul]

/-- **Only the two boundary rows of the cut change.** A plaquette not of the form `(x, 0, 1)`
with `x` in column `i` and row `y` or `y'` is unchanged by the cut twist. -/
theorem gW_cut_twist (hL : 1 < L) (z : SU N) (hz : ∀ g, Commute z g) (β : ℝ) (x0 : Site (d + 2) L) {i y y' : ℕ}
    (hy'L : y' < L) (p : PlaqIdx (d + 2) L)
    (hp : ¬ (p.2.1 = 0 ∧ p.2.2 = 1 ∧ ((p.1 - x0) 0).val = i ∧
      (((p.1 - x0) 1).val = y ∨ ((p.1 - x0) 1).val = y')))
    (U : Site (d + 2) L × Fin (d + 2) → SU N) :
    gW β p (twist z (cutSet x0 i y y') U) = gW β p U := by
  haveI : Fact (1 < L) := ⟨hL⟩
  obtain ⟨x, μ, ν⟩ := p
  unfold gW
  dsimp only at hp ⊢
  split_ifs with hμν
  · have hν0 : ν ≠ 0 := by
      intro h; rw [h] at hμν; exact absurd hμν (Fin.not_lt_zero μ)
    have hstep : ∀ k, (x.step ν - x0) k = (x - x0) k + (if k = ν then 1 else 0) := by
      intro k; simp only [Site.step, unitVec, Pi.sub_apply, Pi.add_apply, Pi.single_apply]; ring
    rw [plaquette_twist z hz _ U x μ ν (by simp [mem_cutSet, hν0]) (by simp [mem_cutSet, hν0])]
    rw [mem_cutSet, mem_cutSet]
    dsimp only
    rw [hstep 0, hstep 1, if_neg (Ne.symm hν0), add_zero]
    by_cases hμ0 : μ = 0
    · by_cases hν1 : ν = 1
      · subst hμ0; subst hν1
        rw [if_pos rfl]
        have hk := ZMod.val_lt ((x - x0) 1)
        have hv : ((x - x0) 1 + 1).val = (((x - x0) 1).val + 1) % L := by rw [ZMod.val_add, ZMod.val_one]
        rw [hv]
        by_cases hxi : ((x - x0) 0).val = i
        · have hne : ((x - x0) 1).val ≠ y ∧ ((x - x0) 1).val ≠ y' := by
            constructor <;> intro h <;> exact hp ⟨rfl, rfl, hxi, by tauto⟩
          rcases Nat.lt_or_ge (((x - x0) 1).val + 1) L with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt]; constructor <;> intro h <;> refine ⟨h.1, h.2.1, ?_, ?_⟩ <;>
              omega
          · have : ((x - x0) 1).val + 1 = L := by omega
            rw [this, Nat.mod_self]; constructor <;> intro h <;> refine ⟨h.1, h.2.1, ?_, ?_⟩ <;>
              omega
        · constructor <;> intro h <;> exact absurd h.2.1 hxi
      · rw [if_neg (Ne.symm hν1), add_zero]
    · constructor <;> intro h <;> exact absurd h.1 hμ0
  · rfl

/-- `(i, r)` is occupied: some plaquette of `Γ` in the `(0,1)` plane sits in column `i`, row `r`. -/
def Occ (x0 : Site (d + 2) L) (Γ : Finset (PlaqIdx (d + 2) L)) (i r : ℕ) : Prop :=
  ∃ p ∈ Γ, p.2.1 = 0 ∧ p.2.2 = 1 ∧ ((p.1 - x0) 0).val = i ∧ ((p.1 - x0) 1).val = r

/-- **Column counting.** If every column `i < a` is occupied in all inside rows or in all outside
rows, then `Γ` has at least `a · min(b, L - b)` plaquettes. -/
theorem card_ge_of_occ (x0 : Site (d + 2) L) (Γ : Finset (PlaqIdx (d + 2) L)) {a b : ℕ}
    (h : ∀ i < a, (∀ r < b, Occ x0 Γ i r) ∨ (∀ r, b ≤ r → r < L → Occ x0 Γ i r)) :
    a * min b (L - b) ≤ Γ.card := by
  classical
  set m := min b (L - b)
  let φ : PlaqIdx (d + 2) L → ℕ × ℕ := fun p => (((p.1 - x0) 0).val, ((p.1 - x0) 1).val)
  set S' := (Γ.filter fun p => p.2.1 = 0 ∧ p.2.2 = 1).image φ
  have hS' : S'.card ≤ Γ.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  let r : ℕ → ℕ → ℕ := fun i j => if (∀ r < b, Occ x0 Γ i r) then j else b + j
  have hmaps : ∀ ij ∈ Finset.range a ×ˢ Finset.range m, (ij.1, r ij.1 ij.2) ∈ S' := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    rw [Finset.mem_range] at hi hj
    have hocc : Occ x0 Γ ij.1 (r ij.1 ij.2) := by
      by_cases hin : ∀ r < b, Occ x0 Γ ij.1 r
      · rw [show r ij.1 ij.2 = ij.2 from if_pos hin]
        exact hin _ (lt_of_lt_of_le hj (min_le_left _ _))
      · have hout := (h ij.1 hi).resolve_left hin
        rw [show r ij.1 ij.2 = b + ij.2 from if_neg hin]
        exact hout _ (by omega) (by have := min_le_right b (L - b); omega)
    obtain ⟨p, hpΓ, h1, h2, h3, h4⟩ := hocc
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpΓ, h1, h2⟩, Prod.ext h3 h4⟩
  have hinj : Set.InjOn (fun ij : ℕ × ℕ => (ij.1, r ij.1 ij.2))
      ↑(Finset.range a ×ˢ Finset.range m) := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, hr⟩ := heq
    simp only [r] at hr
    split_ifs at hr <;> simp only [Prod.mk.injEq, true_and] <;> omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  exact hcard.trans hS'

/-- **The cut condition** for rectangular loops: every polymer with fewer than
`a · min(b, L - b)` plaquettes is cut by some centre twist. -/
theorem rect_cut (hN : 2 ≤ N) (β : ℝ) (x0 : Site (d + 2) L) {a b : ℕ} (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L)
    (Γ : Finset (PlaqIdx (d + 2) L)) (hΓ : Γ.card < a * min b (L - b)) :
    ∃ (z : SU N) (T : Finset (Site (d + 2) L × Fin (d + 2))) (c : ℂ), c ≠ 1 ∧
      (∀ U, obs (rectWord x0 a b) (rectOrient x0 b) (twist z T U) =
        c * obs (rectWord x0 a b) (rectOrient x0 b) U) ∧
      ∀ p ∈ Γ, ∀ U, gW β p (twist z T U) = gW β p U := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨i, hi, hin, hout⟩ : ∃ i < a, ¬ (∀ r < b, Occ x0 Γ i r) ∧
      ¬ (∀ r, b ≤ r → r < L → Occ x0 Γ i r) := by
    by_contra hne
    have : ∀ i < a, (∀ r < b, Occ x0 Γ i r) ∨ (∀ r, b ≤ r → r < L → Occ x0 Γ i r) := by
      intro i hi
      by_contra h'
      exact hne ⟨i, hi, not_or.mp h'⟩
    exact absurd (card_ge_of_occ x0 Γ this) (not_le.mpr hΓ)
  obtain ⟨y, hyb, hyo⟩ : ∃ y, y < b ∧ ¬ Occ x0 Γ i y := by
    by_contra h'
    exact hin fun r hr => by by_contra h''; exact h' ⟨r, hr, h''⟩
  obtain ⟨y', hby', hy'L, hy'o⟩ : ∃ y', b ≤ y' ∧ y' < L ∧ ¬ Occ x0 Γ i y' := by
    by_contra h'
    exact hout fun r hr hrL => by by_contra h''; exact h' ⟨r, hr, hrL, h''⟩
  have hy'L' : y' < L := hy'L
  refine ⟨(centreSU N hN0)⁻¹, cutSet x0 i y y', rootOfUnity N,
    (isPrimitiveRoot_rootOfUnity hN0).ne_one (by omega),
    obs_rect_twist hN0 x0 haL hbL hi hyb hby', fun p hp U => ?_⟩
  refine gW_cut_twist (by omega) _ (fun g => (centreSU_commute hN0 g).inv_left) β x0 hy'L p ?_ U
  rintro ⟨h1, h2, h3, h4 | h4⟩
  · exact hyo ⟨p, hp, h1, h2, h3, h4⟩
  · exact hy'o ⟨p, hp, h1, h2, h3, h4⟩

end Rectangle

section Final

variable {d L : ℕ} [NeZero L]

/-- `gW β p` depends only on the links of `p`. -/
theorem gW_local' (β : ℝ) (p : PlaqIdx d L) (U V : Site d L × Fin d → SU N)
    (h : ∀ e ∈ plaqSupp p, U e = V e) : gW β p U = gW β p V := by
  obtain ⟨x, μ, ν⟩ := p
  unfold gW
  dsimp only
  split_ifs with hμν
  · have hs : ∀ e ∈ ({(x, μ), (x.step μ, ν), (x.step ν, μ), (x, ν)} :
        Finset (Site d L × Fin d)), U e = V e := by
      intro e he; apply h; unfold plaqSupp; dsimp only; rw [if_pos hμν]; exact he
    have : plaquette (curryF U) x μ ν = plaquette (curryF V) x μ ν := by
      unfold plaquette curryF
      rw [hs (x, μ) (by simp), hs (x.step μ, ν) (by simp), hs (x.step ν, μ) (by simp),
        hs (x, ν) (by simp)]
    rw [this]
  · rfl

open Classical in
/-- **Area law for rectangular Wilson loops at strong coupling, dimension `d + 2`.**
For SU(N), `N ≥ 2`, the `a × b` rectangle `W` in the `(0,1)` plane of the periodic lattice
`(ℤ/L)^(d+2)` with any base point (`a < L`, `1 ≤ b < L`), and any `K ≥ 1`, `w` with
`(1 + w K^3)^{2(d+1)} ≤ K` and `q = 1 - exp(-2|β|) ≤ w`:
`‖E[tr W]‖ ≤ N · K^{2(a+b)} · (q / w)^{a · min(b, L - b)}`. -/
theorem wilson_rect_area_law (hN : 2 ≤ N) (β : ℝ) (x0 : Site (d + 2) L) {a b : ℕ} (haL : a < L) (hb1 : 1 ≤ b)
    (hbL : b < L) {K w : ℝ} (hK : 1 ≤ K) (hw : (1 + w * K ^ 3) ^ (2 * (d + 1)) ≤ K)
    (hqw : 1 - Real.exp (-2 * |β|) ≤ w) :
    ‖∫ V, obs (rectWord x0 a b) (rectOrient x0 b) (fun e => V e.1 e.2)
        ∂(yangMillsMeasure (d + 2) L N β)‖ ≤
      N * K ^ (2 * (a + b)) * ((1 - Real.exp (-2 * |β|)) / w) ^ (a * min b (L - b)) := by
  set ℓ := rectWord (N := N) x0 a b with hℓ
  set o := rectOrient x0 b with ho
  set A := (varsG ℓ).toFinset with hA
  set n := a * min b (L - b) with hn
  set q := 1 - Real.exp (-2 * |β|) with hqdef
  set μE := Measure.pi fun _ : Site (d + 2) L × Fin (d + 2) => haarSU N with hμE
  set W : (Site (d + 2) L × Fin (d + 2) → SU N) → ℝ :=
    fun U => ∏ p : PlaqIdx (d + 2) L, (1 + gW β p U) with hW
  set C := Real.exp (-(β + |β|) * numPlaquettes (d + 2) L) with hC
  have hCpos : 0 < C := Real.exp_pos _
  have hobsc : Continuous fun V : GaugeField (d + 2) L (SU N) => obs ℓ o (fun e => V e.1 e.2) :=
    (continuous_obs ℓ o).comp (continuous_pi fun e =>
      (continuous_apply e.2).comp (continuous_apply e.1))
  rw [integral_yangMills_eq β hobsc]
  have hcur := measurePreserving_curry_pi (ι := Site (d + 2) L) (κ := Fin (d + 2)) (haarSU N)
  have hnum : ∫ V, ((Real.exp (-wilsonActionSU N β V) : ℝ) : ℂ) * obs ℓ o (fun e => V e.1 e.2)
      ∂(linkMeasure (d + 2) L N) = (C : ℂ) * ∫ U, obs ℓ o U * ((W U : ℝ) : ℂ) ∂μE := by
    rw [linkMeasure, ← hcur.integral_comp' (fun V : GaugeField (d + 2) L (SU N) =>
      ((Real.exp (-wilsonActionSU N β V) : ℝ) : ℂ) * obs ℓ o (fun e => V e.1 e.2)),
      ← integral_const_mul]
    congr 1; funext U
    show ((Real.exp (-wilsonActionSU N β (curryF U)) : ℝ) : ℂ) * obs ℓ o U = _
    rw [exp_neg_action_eq, Complex.ofReal_mul]
    simp only [hW, hC]
    ring
  have hden : ∫ V, Real.exp (-wilsonActionSU N β V) ∂(linkMeasure (d + 2) L N) =
      C * ∫ U, W U ∂μE := by
    rw [linkMeasure, ← hcur.integral_comp' (fun V : GaugeField (d + 2) L (SU N) =>
      Real.exp (-wilsonActionSU N β V)), ← integral_const_mul]
    congr 1; funext U
    exact exp_neg_action_eq β U
  have hW1 : ∀ U, 1 ≤ W U := fun U => by
    calc (1 : ℝ) = ∏ _p : PlaqIdx (d + 2) L, (1 : ℝ) := by simp
      _ ≤ W U := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun p _ => by linarith [gW_nonneg β p U])
  have hWc : Continuous W := continuous_finsetProd _ fun p _ =>
    continuous_const.add (continuous_gW β p)
  have hJ : 1 ≤ ∫ U, W U ∂μE := by
    calc (1 : ℝ) = ∫ _U, (1 : ℝ) ∂μE := by simp
      _ ≤ ∫ U, W U ∂μE := integral_mono (integrable_const 1)
          (hWc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hW1
  have hJpos : 0 < ∫ U, W U ∂μE := by linarith
  have hG : 0 ≤ Real.exp (2 * |β|) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * |β| by positivity)]
  have hbound := area_law_bound ℓ o plaqSupp (gW β) (continuous_gW β) hG (gW_nonneg β)
    (gW_le β) (gW_local' β) n (fun S hS => rect_cut hN β x0 haL hb1 hbL _ hS)
  have hq : (Real.exp (2 * |β|) - 1) / (1 + (Real.exp (2 * |β|) - 1)) = q := by
    rw [hqdef, add_sub_cancel, sub_div, div_self (Real.exp_pos _).ne', neg_mul, Real.exp_neg,
      one_div]
  rw [hq] at hbound
  have hq0 : 0 ≤ q := by
    have : Real.exp (-2 * |β|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg β])
    linarith
  have hD : ∀ (e : Site (d + 2) L × Fin (d + 2)) (R : Finset (PlaqIdx (d + 2) L)),
      (R.filter fun p => e ∈ plaqSupp p).card ≤ 2 * (d + 1) := fun e R =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ R))).trans
      ((card_plaq_containing_le e).trans (by omega))
  have hsum := growSum_tail_le plaqSupp hq0 hqw (K := K) (s := 3) hK
    (fun p => card_plaqSupp_le p) hD hw A Finset.univ n
  have hAc : A.card ≤ 2 * (a + b) := by
    refine (List.toFinset_card_le _).trans (le_of_eq ?_)
    rw [hℓ, rectWord, varsG_map_inr, length_rectLinks]
  have h2A : K ^ A.card ≤ K ^ (2 * (a + b)) := pow_le_pow_right₀ hK hAc
  have hr0 : 0 ≤ (q / w) ^ n := pow_nonneg (div_nonneg hq0 (hq0.trans hqw)) _
  rw [hnum, hden, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hCpos.le, Real.norm_of_nonneg (mul_pos hCpos hJpos).le,
    mul_div_mul_left _ _ hCpos.ne', div_le_iff₀ hJpos]
  calc ‖∫ U, obs ℓ o U * ((W U : ℝ) : ℂ) ∂μE‖
      ≤ N * (∑ Γ ∈ (Finset.univ : Finset (PlaqIdx (d + 2) L)).powerset with
            Grows plaqSupp A Γ ∧ n ≤ Γ.card, q ^ Γ.card) * ∫ U, W U ∂μE := hbound
    _ ≤ N * ((q / w) ^ n * K ^ (2 * (a + b))) * ∫ U, W U ∂μE := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hsum.trans (mul_le_mul_of_nonneg_left h2A hr0)) (Nat.cast_nonneg _)) hJpos.le
    _ = _ := by ring

/-- **Area law in four dimensions.** For SU(N), `N ≥ 2`, on the periodic lattice `(ℤ/L)^4`, the
`a × b` rectangular Wilson loop with any base point (`a < L`, `1 ≤ b < L`) satisfies
`‖E[tr W]‖ ≤ N · (9/4)^{a+b} · (49 q)^{a · min(b, L - b)}`, `q = 1 - exp(-2|β|)`,
whenever `49 q ≤ 1`. The bound does not depend on `L` except through `min(b, L - b)`; for
`L ≥ 2b` the exponent is the area `a b`. -/
theorem wilson_rect_area_law_4D (hN : 2 ≤ N) (β : ℝ) (x0 : Site 4 L) {a b : ℕ} (haL : a < L) (hb1 : 1 ≤ b)
    (hbL : b < L) (hq : 49 * (1 - Real.exp (-2 * |β|)) ≤ 1) :
    ‖∫ V, obs (rectWord (d := 2) x0 a b) (rectOrient x0 b) (fun e => V e.1 e.2)
        ∂(yangMillsMeasure 4 L N β)‖ ≤
      N * (9 / 4) ^ (a + b) * (49 * (1 - Real.exp (-2 * |β|))) ^ (a * min b (L - b)) := by
  have h := wilson_rect_area_law (d := 2) hN β x0 haL hb1 hbL (K := 3 / 2) (w := 1 / 49)
    (by norm_num) (by norm_num) (by linarith)
  have e1 : ((3 : ℝ) / 2) ^ (2 * (a + b)) = (9 / 4) ^ (a + b) := by rw [pow_mul]; norm_num
  have e2 : (1 - Real.exp (-2 * |β|)) / (1 / 49) = 49 * (1 - Real.exp (-2 * |β|)) := by
    field_simp
  rw [e1, e2] at h
  exact h

end Final

end YangMills
