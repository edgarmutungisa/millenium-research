/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# The rectangular Wilson loop is a closed lattice path

`rectWord x0 a b` was defined by listing links. Here we prove that, with the orientation
`rectOrient x0 b`, consecutive links share an endpoint and the last link ends where the first one
starts. So the observable in the area-law theorems is the holonomy of a closed path around the
`a × b` rectangle with corner `x0`, as intended, and not merely a list of links.
-/
import YangMills.AreaLaw4D

namespace YangMills

set_option linter.unusedSectionVars false

variable {d L : ℕ} [NeZero L]

/-- Start of an oriented link: `x` if traversed forwards, `x + e_μ` if backwards. -/
def linkStart (o : Site (d + 2) L × Fin (d + 2) → Bool) (e : Site (d + 2) L × Fin (d + 2)) :
    Site (d + 2) L :=
  if o e then e.1 else e.1.step e.2

/-- End of an oriented link. -/
def linkEnd (o : Site (d + 2) L × Fin (d + 2) → Bool) (e : Site (d + 2) L × Fin (d + 2)) :
    Site (d + 2) L :=
  if o e then e.1.step e.2 else e.1

theorem pt_zero_zero : (pt (d := d) (L := L) 0 0) = 0 := by
  funext k; simp [pt]

theorem pt_step_zero (u v : ℕ) :
    (pt (d := d) (L := L) u v).step 0 = pt (u + 1) v := by
  funext k
  simp only [Site.step, unitVec, Pi.add_apply, Pi.single_apply, pt]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k = 1 <;> simp [h0, h1]

theorem pt_step_one (u v : ℕ) :
    (pt (d := d) (L := L) u v).step 1 = pt u (v + 1) := by
  funext k
  simp only [Site.step, unitVec, Pi.add_apply, Pi.single_apply, pt]
  by_cases h0 : k = 0
  · simp [h0, Fin.zero_ne_one (n := d)]
  · by_cases h1 : k = 1 <;> simp [h0, h1]

theorem step_add (x y : Site (d + 2) L) (μ : Fin (d + 2)) : (x + y).step μ = x + y.step μ := by
  simp only [Site.step]; abel

theorem natCast_ne_zero_of_lt {n : ℕ} (h1 : 1 ≤ n) (h : n < L) : ((n : ℕ) : ZMod L) ≠ 0 := by
  intro h0
  have := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt h, ZMod.val_zero] at this
  omega

theorem last_map_range {α : Type*} (f : ℕ → α) (n : ℕ) :
    ((List.range (n + 1)).map f).getLast? = some (f n) := by simp [List.range_succ]

theorem head_map_range {α : Type*} (f : ℕ → α) (n : ℕ) :
    ((List.range (n + 1)).map f).head? = some (f 0) := by simp [List.range_succ_eq_map]

theorem head_rev_map_range {α : Type*} (f : ℕ → α) (n : ℕ) :
    ((List.range (n + 1)).reverse.map f).head? = some (f n) := by simp [List.range_succ]

theorem last_rev_map_range {α : Type*} (f : ℕ → α) (n : ℕ) :
    ((List.range (n + 1)).reverse.map f).getLast? = some (f 0) := by
  simp [List.range_succ_eq_map]

section
variable {x0 : Site (d + 2) L} {a b : ℕ}

theorem rectOrient_bottom (hb1 : 1 ≤ b) (hbL : b < L) (i : ℕ) :
    rectOrient x0 b (x0 + pt i 0, 0) = true := by
  have hb := natCast_ne_zero_of_lt hb1 hbL
  simp [rectOrient, add_sub_cancel_left, pt_one, Ne.symm hb, Fin.zero_ne_one (n := d)]

theorem rectOrient_right (ha1 : 1 ≤ a) (haL : a < L) (j : ℕ) :
    rectOrient x0 b (x0 + pt a j, 1) = true := by
  have ha := natCast_ne_zero_of_lt ha1 haL
  simp [rectOrient, add_sub_cancel_left, pt_zero, ha, Ne.symm (Fin.zero_ne_one (n := d))]

theorem rectOrient_top (i : ℕ) : rectOrient x0 b (x0 + pt i b, 0) = false := by
  simp [rectOrient, add_sub_cancel_left, pt_one]

theorem rectOrient_left (j : ℕ) : rectOrient x0 b (x0 + pt 0 j, 1) = false := by
  simp [rectOrient, add_sub_cancel_left, pt_zero]

end

/-- **The rectangle word is a closed path.** For `1 ≤ a, b < L`, consecutive links of
`rectLinks x0 a b`, oriented by `rectOrient x0 b`, share an endpoint, and the last link ends
where the first one starts. -/
theorem rect_isClosedPath (x0 : Site (d + 2) L) {a b : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (hb1 : 1 ≤ b) (hbL : b < L) :
    (rectLinks x0 a b).IsChain
        (fun e f => linkEnd (rectOrient x0 b) e = linkStart (rectOrient x0 b) f) ∧
      ∀ e ∈ (rectLinks x0 a b).getLast?, ∀ f ∈ (rectLinks x0 a b).head?,
        linkEnd (rectOrient x0 b) e = linkStart (rectOrient x0 b) f := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hB : ∀ i : ℕ, linkStart (rectOrient x0 (b' + 1)) (x0 + pt i 0, 0) = x0 + pt i 0 ∧
      linkEnd (rectOrient x0 (b' + 1)) (x0 + pt i 0, 0) = x0 + pt (i + 1) 0 := fun i => by
    simp [linkStart, linkEnd, rectOrient_bottom hb1 hbL, step_add, pt_step_zero]
  have hR : ∀ j : ℕ, linkStart (rectOrient x0 (b' + 1)) (x0 + pt (a' + 1) j, 1) =
        x0 + pt (a' + 1) j ∧
      linkEnd (rectOrient x0 (b' + 1)) (x0 + pt (a' + 1) j, 1) = x0 + pt (a' + 1) (j + 1) :=
    fun j => by
    simp [linkStart, linkEnd, rectOrient_right ha1 haL, step_add, pt_step_one]
  have hT : ∀ i : ℕ, linkStart (rectOrient x0 (b' + 1)) (x0 + pt i (b' + 1), 0) =
        x0 + pt (i + 1) (b' + 1) ∧
      linkEnd (rectOrient x0 (b' + 1)) (x0 + pt i (b' + 1), 0) = x0 + pt i (b' + 1) := fun i => by
    simp [linkStart, linkEnd, rectOrient_top, step_add, pt_step_zero]
  have hL : ∀ j : ℕ, linkStart (rectOrient x0 (b' + 1)) (x0 + pt 0 j, 1) = x0 + pt 0 (j + 1) ∧
      linkEnd (rectOrient x0 (b' + 1)) (x0 + pt 0 j, 1) = x0 + pt 0 j := fun j => by
    simp [linkStart, linkEnd, rectOrient_left, step_add, pt_step_one]
  have ne : ∀ {α : Type} (f : ℕ → α) (n : ℕ), (List.range (n + 1)).map f ≠ [] := by simp
  have ne' : ∀ {α : Type} (f : ℕ → α) (n : ℕ), (List.range (n + 1)).reverse.map f ≠ [] := by simp
  refine ⟨?_, ?_⟩
  · simp only [rectLinks]
    refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨List.isChain_append.mpr
      ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.isChain_map, List.isChain_range]
      intro m _; rw [(hB m).2, (hB m.succ).1]
    · rw [List.isChain_map, List.isChain_range]
      intro m _; rw [(hR m).2, (hR m.succ).1]
    · intro x hx y hy
      rw [last_map_range] at hx; rw [head_map_range] at hy
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy
      rw [(hB _).2, (hR 0).1]
    · rw [List.map_reverse, List.isChain_reverse, List.isChain_map, List.isChain_range]
      intro m _; rw [(hT m.succ).2, (hT m).1]
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (ne _ _), last_map_range] at hx
      rw [head_rev_map_range] at hy
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy
      rw [(hR _).2, (hT _).1]
    · rw [List.map_reverse, List.isChain_reverse, List.isChain_map, List.isChain_range]
      intro m _; rw [(hL m.succ).2, (hL m).1]
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (ne' _ _), last_rev_map_range] at hx
      rw [head_rev_map_range] at hy
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy
      rw [(hT _).2, (hL _).1]
  · intro x hx y hy
    simp only [rectLinks] at hx hy
    rw [List.getLast?_append_of_ne_nil _ (ne' _ _), last_rev_map_range] at hx
    rw [List.append_assoc, List.append_assoc, List.head?_append_of_ne_nil _ (ne _ _),
      head_map_range] at hy
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy
    rw [(hL _).2, (hB _).1]

end YangMills
