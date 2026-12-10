/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Group algebra for the non-abelian Wilson loop on a rectangle

Pure algebra in an arbitrary (non-commutative) group. Products are ordered and indexed by
natural numbers through `List.range`.

* `row_identity`: along one row of plaquettes,
  `v n = (A h n)⁻¹ · Q n · v 0 · A h' n`, where `A h n = h 0 ⋯ h (n-1)` and
  `Q n = (A_{n-1} p_{n-1} A_{n-1}⁻¹) ⋯ (A_0 p_0 A_0⁻¹)`;
* `telescope`: `R 0 · C 0 ⋯ C (n-1) = (Q 0 v 0) ⋯ (Q (n-1) v (n-1)) · R n` when
  `C t = (R t)⁻¹ Q t v t R (t+1)`.
-/
import Mathlib

namespace YangMills

variable {G : Type*} [Group G]

/-- Ordered product `f 0 · f 1 ⋯ f (n-1)`. -/
def oprod (f : ℕ → G) (n : ℕ) : G := ((List.range n).map f).prod

@[simp] theorem oprod_zero (f : ℕ → G) : oprod f 0 = 1 := rfl

theorem oprod_succ (f : ℕ → G) (n : ℕ) : oprod f (n + 1) = oprod f n * f n := by
  simp [oprod, List.range_succ]

/-- `Qn h p n = (A_{n-1} p_{n-1} A_{n-1}⁻¹) ⋯ (A_0 p_0 A_0⁻¹)` with `A_k = oprod h k`. -/
def Qn (h p : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => oprod h n * p n * (oprod h n)⁻¹ * Qn h p n

theorem row_identity (h h' v p : ℕ → G) (n : ℕ)
    (hp : ∀ k < n, p k = h k * v (k + 1) * (h' k)⁻¹ * (v k)⁻¹) :
    v n = (oprod h n)⁻¹ * Qn h p n * v 0 * oprod h' n := by
  induction n with
  | zero => simp [Qn]
  | succ n ih =>
    have hv : v (n + 1) = (h n)⁻¹ * p n * v n * h' n := by
      rw [hp n (Nat.lt_succ_self n)]; group
    rw [hv, ih fun k hk => hp k (Nat.lt_succ_of_lt hk), oprod_succ, oprod_succ, Qn]
    group

theorem Qn_one (h : ℕ → G) (n : ℕ) : Qn h (fun _ => 1) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Qn, ih]

theorem telescope (R C Q v : ℕ → G) (n : ℕ)
    (hC : ∀ t < n, C t = (R t)⁻¹ * Q t * v t * R (t + 1)) :
    R 0 * oprod C n = oprod (fun t => Q t * v t) n * R n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oprod_succ, oprod_succ, ← mul_assoc, ih fun t ht => hC t (Nat.lt_succ_of_lt ht),
      hC n (Nat.lt_succ_self n)]
    group

theorem oprod_congr {f g : ℕ → G} {n : ℕ} (h : ∀ k < n, f k = g k) : oprod f n = oprod g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oprod_succ, oprod_succ, ih fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

/-- Extend `f : Fin n → G` by `1` to all of `ℕ`. -/
def ext1 {n : ℕ} (f : Fin n → G) (k : ℕ) : G := if h : k < n then f ⟨k, h⟩ else 1

/-- Extend `f : Fin a → Fin b → G` by `1` to all of `ℕ × ℕ`. -/
def ext2 {a b : ℕ} (f : Fin a → Fin b → G) (t k : ℕ) : G :=
  if h : t < a ∧ k < b then f ⟨t, h.1⟩ ⟨k, h.2⟩ else 1

theorem ofFn_prod_eq_oprod {n : ℕ} (f : Fin n → G) : (List.ofFn f).prod = oprod (ext1 f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, ih, oprod_succ]
    congr 1
    · exact oprod_congr fun k hk => by simp [ext1, hk, Nat.lt_succ_of_lt hk]
    · simp [ext1, Fin.last]

/-! ### Words in a group -/

section Words

variable {ι : Type*}

/-- Evaluate a word whose letters are constants `inl g` or variables `inr j`. -/
def evalG (ℓ : List (G ⊕ ι)) (P : ι → G) : G := (ℓ.map (Sum.elim id P)).prod

/-- The variables of a word, in order. -/
def varsG (ℓ : List (G ⊕ ι)) : List ι := ℓ.filterMap Sum.getRight?

@[simp] theorem evalG_nil (P : ι → G) : evalG [] P = 1 := rfl

@[simp] theorem evalG_cons (a : G ⊕ ι) (ℓ) (P : ι → G) :
    evalG (a :: ℓ) P = Sum.elim id P a * evalG ℓ P := by simp [evalG]

@[simp] theorem evalG_append (ℓ ℓ' : List (G ⊕ ι)) (P : ι → G) :
    evalG (ℓ ++ ℓ') P = evalG ℓ P * evalG ℓ' P := by simp [evalG]

omit [Group G] in
@[simp] theorem varsG_nil : varsG ([] : List (G ⊕ ι)) = [] := rfl

omit [Group G] in
@[simp] theorem varsG_cons_inl (g : G) (ℓ : List (G ⊕ ι)) :
    varsG (Sum.inl g :: ℓ) = varsG ℓ := by simp [varsG, List.filterMap_cons, Sum.getRight?]

omit [Group G] in
@[simp] theorem varsG_cons_inr (j : ι) (ℓ : List (G ⊕ ι)) :
    varsG (Sum.inr j :: ℓ) = j :: varsG ℓ := by simp [varsG]

omit [Group G] in
@[simp] theorem varsG_append (ℓ ℓ' : List (G ⊕ ι)) :
    varsG (ℓ ++ ℓ') = varsG ℓ ++ varsG ℓ' := by simp [varsG]

end Words

/-! ### The Wilson-loop word on an `L × T` rectangle -/

section Rectangle

variable {L T : ℕ}

/-- Letter for plaquette `(t, k)`: the variable if it exists, else the constant `1`. -/
def slot (T L t k : ℕ) : G ⊕ (Fin T × Fin L) :=
  if h : t < T ∧ k < L then Sum.inr (⟨t, h.1⟩, ⟨k, h.2⟩) else Sum.inl 1

/-- The word for `Q_t`: `(A p A⁻¹)` letters in descending `k`. -/
def qG (H : Fin (T + 1) → Fin L → G) (t : ℕ) : ℕ → List (G ⊕ (Fin T × Fin L))
  | 0 => []
  | n + 1 => Sum.inl (oprod (ext2 H t) n) :: slot T L t n ::
      Sum.inl (oprod (ext2 H t) n)⁻¹ :: qG H t n

/-- Rows `0, …, m-1`: `Q_0 v_0 Q_1 v_1 ⋯`. -/
def rowsG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) : ℕ → List (G ⊕ (Fin T × Fin L))
  | 0 => []
  | m + 1 => rowsG H v m ++ (qG H m L ++ [Sum.inl (ext1 v m)])

/-- The full word: `Q_0 v_0 ⋯ Q_{T-1} v_{T-1} (v_0 ⋯ v_{T-1})⁻¹`. -/
def wordG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) : List (G ⊕ (Fin T × Fin L)) :=
  rowsG H v T ++ [Sum.inl (oprod (ext1 v) T)⁻¹]

theorem elim_slot (P : Fin T × Fin L → G) (t k : ℕ) :
    Sum.elim id P (slot T L t k) = ext2 (fun t x => P (t, x)) t k := by
  unfold slot ext2; split_ifs <;> rfl

theorem evalG_qG (H : Fin (T + 1) → Fin L → G) (P : Fin T × Fin L → G) (t n : ℕ) :
    evalG (qG H t n) P = Qn (ext2 H t) (ext2 (fun t x => P (t, x)) t) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qG, evalG_cons, Sum.elim_inl, id, elim_slot, ih, Qn, mul_assoc]

theorem evalG_rowsG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) (P : Fin T × Fin L → G)
    (m : ℕ) : evalG (rowsG H v m) P =
      oprod (fun t => Qn (ext2 H t) (ext2 (fun t x => P (t, x)) t) L * ext1 v t) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rowsG, ih, oprod_succ, evalG_qG]

theorem evalG_wordG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) (P : Fin T × Fin L → G) :
    evalG (wordG H v) P =
      oprod (fun t => Qn (ext2 H t) (ext2 (fun t x => P (t, x)) t) L * ext1 v t) T *
        (oprod (ext1 v) T)⁻¹ := by
  simp [wordG, evalG_rowsG]

theorem evalG_wordG_one (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) :
    evalG (wordG H v) (fun _ => 1) = 1 := by
  have h1 : ∀ t, ext2 (fun (_ : Fin T) (_ : Fin L) => (1 : G)) t = fun _ => 1 := fun t => by
    funext k; unfold ext2; split_ifs <;> rfl
  simp [evalG_wordG, h1, Qn_one]

theorem mem_varsG_qG (H : Fin (T + 1) → Fin L → G) (t n : ℕ) (j : Fin T × Fin L) :
    j ∈ varsG (qG H t n) ↔ j.1.val = t ∧ j.2.val < n := by
  induction n with
  | zero => simp [qG]
  | succ n ih =>
    simp only [qG, varsG_cons_inl]
    unfold slot
    split_ifs with h
    · simp only [varsG_cons_inr, varsG_cons_inl, List.mem_cons, ih, Prod.ext_iff, Fin.ext_iff]
      omega
    · simp only [varsG_cons_inl, varsG_cons_inl, ih]
      have := j.1.isLt; have := j.2.isLt
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_contra h3
        exact h ⟨by omega, by omega⟩

theorem nodup_varsG_qG (H : Fin (T + 1) → Fin L → G) (t n : ℕ) : (varsG (qG H t n)).Nodup := by
  induction n with
  | zero => simp [qG]
  | succ n ih =>
    simp only [qG, varsG_cons_inl]
    unfold slot
    split_ifs with h
    · simp only [varsG_cons_inr, varsG_cons_inl, List.nodup_cons, ih, and_true,
        mem_varsG_qG]
      simp
    · simpa using ih

theorem mem_varsG_rowsG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) (m : ℕ)
    (j : Fin T × Fin L) : j ∈ varsG (rowsG H v m) ↔ j.1.val < m := by
  induction m with
  | zero => simp [rowsG]
  | succ m ih =>
    have := j.2.isLt
    simp only [rowsG, varsG_append, List.mem_append, ih, mem_varsG_qG, varsG_cons_inl,
      varsG_nil, List.not_mem_nil, or_false]
    omega

theorem nodup_varsG_rowsG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) (m : ℕ) :
    (varsG (rowsG H v m)).Nodup := by
  induction m with
  | zero => simp [rowsG]
  | succ m ih =>
    simp only [rowsG, varsG_append, varsG_cons_inl, varsG_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨ih, nodup_varsG_qG H m L, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [mem_varsG_rowsG] at ha
    rw [mem_varsG_qG] at hb
    omega

theorem varsG_wordG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) :
    varsG (wordG H v) = varsG (rowsG H v T) := by simp [wordG]

theorem nodup_varsG_wordG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) :
    (varsG (wordG H v)).Nodup := by
  rw [varsG_wordG]; exact nodup_varsG_rowsG H v T

theorem length_varsG_wordG (H : Fin (T + 1) → Fin L → G) (v : Fin T → G) :
    (varsG (wordG H v)).length = T * L := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_varsG_wordG H v)]
  have : (varsG (wordG H v)).toFinset = Finset.univ := by
    ext j
    simp only [List.mem_toFinset, varsG_wordG, mem_varsG_rowsG, Finset.mem_univ, iff_true]
    exact j.1.isLt
  rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end Rectangle

end YangMills
