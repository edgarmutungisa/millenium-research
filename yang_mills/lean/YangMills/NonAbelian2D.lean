/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# The non-abelian Wilson loop in two dimensions

On the open `L × T` rectangle with free boundary, for `G = SU(N)` and the Wilson action,
`E[tr W] = N · w ^ (T·L)` where `W` is the ordered product of links around the boundary
and `w = E_ν[tr U] / N` is the normalised one-plaquette mean of the character.

The proof: (1) `wilsonNA_eq_evalG` writes `W` as a word in the plaquettes, each occurring
once, with constants built from the horizontal links and the first vertical links;
(2) `ym2_map_skew2` makes these constants and the plaquettes independent; (3)
`integral_trace_evalW` integrates the plaquettes out, each one replaced by `w · 1`.
-/
import YangMills.Loop
import YangMills.Word
import YangMills.Joint
import YangMills.Curry

namespace YangMills

open MeasureTheory Measure Set Function Matrix
open scoped ENNReal

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The Wilson loop around the boundary of the `L × T` rectangle, read counterclockwise from
the corner `(0, 0)`: bottom row, right column, top row backwards, left column downwards. -/
def wilsonNA {L T : ℕ} (U : Field2 G L T) : G :=
  (List.ofFn (U.1 0)).prod * (List.ofFn fun t => U.2 t (Fin.last L)).prod *
    ((List.ofFn (U.1 (Fin.last T))).prod)⁻¹ * ((List.ofFn fun t => U.2 t 0).prod)⁻¹

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **The Wilson loop is a word in the plaquettes** with each plaquette occurring once. -/
theorem wilsonNA_eq_evalG {L T : ℕ} (U : Field2 G L T) :
    wilsonNA U = evalG (wordG U.1 fun t => U.2 t 0) fun j => plaq2 U j.1 j.2 := by
  set H := U.1
  set V := U.2
  set R : ℕ → G := fun t => oprod (ext2 H t) L
  set Q : ℕ → G := fun t => Qn (ext2 H t) (ext2 (fun t x => plaq2 U t x) t) L
  set v : ℕ → G := ext1 fun t => V t 0
  set C : ℕ → G := ext1 fun t => V t (Fin.last L)
  have hrow : ∀ t < T, C t = (R t)⁻¹ * Q t * v t * R (t + 1) := by
    intro t ht
    have h := row_identity (ext2 H t) (ext2 H (t + 1)) (ext2 V t)
      (ext2 (fun t x => plaq2 U t x) t) L (fun k hk => by
        have h1 : t < T + 1 := by omega
        have h2 : t + 1 < T + 1 := by omega
        have h3 : k < L + 1 := by omega
        have h4 : k + 1 < L + 1 := by omega
        simp [ext2, ht, hk, h1, h2, h3, h4, plaq2, H, V, Fin.castSucc, Fin.succ, Fin.castAdd,
          Fin.castLE])
    have hC : C t = ext2 V t L := by simp [C, ext1, ext2, ht, Fin.last]
    have hv : v t = ext2 V t 0 := by simp [v, ext1, ext2, ht]
    rw [hC, h, hv]
  have hR0 : (List.ofFn (H 0)).prod = R 0 := by
    rw [ofFn_prod_eq_oprod]; exact oprod_congr fun k hk => by simp [ext1, ext2, hk]
  have hRT : (List.ofFn (H (Fin.last T))).prod = R T := by
    rw [ofFn_prod_eq_oprod]; exact oprod_congr fun k hk => by simp [ext1, ext2, hk, Fin.last]
  have hCT : (List.ofFn fun t => V t (Fin.last L)).prod = oprod C T := ofFn_prod_eq_oprod _
  have hvT : (List.ofFn fun t => V t 0).prod = oprod v T := ofFn_prod_eq_oprod _
  have htel := telescope R C Q v T hrow
  rw [wilsonNA, hR0, hRT, hCT, hvT, htel, evalG_wordG]
  simp only [mul_inv_cancel_right]
  rfl

end Group

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Y : Type*} [TopologicalSpace Y]

theorem continuous_oprod {f : Y → ℕ → G} (hf : ∀ k, Continuous fun y => f y k) (n : ℕ) :
    Continuous fun y => oprod (f y) n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => simp only [oprod_succ]; exact ih.mul (hf n)

theorem continuous_Qn {h p : Y → ℕ → G} (hh : ∀ k, Continuous fun y => h y k)
    (hp : ∀ k, Continuous fun y => p y k) (n : ℕ) : Continuous fun y => Qn (h y) (p y) n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [Qn]
    have hA := continuous_oprod hh n
    exact ((hA.mul (hp n)).mul hA.inv).mul ih

omit [IsTopologicalGroup G] in
theorem continuous_ext2 {a b : ℕ} {F : Y → Fin a → Fin b → G} (hF : Continuous F) (t k : ℕ) :
    Continuous fun y => ext2 (F y) t k := by
  unfold ext2
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp hF)
  · exact continuous_const

omit [IsTopologicalGroup G] in
theorem continuous_ext1 {a : ℕ} {F : Y → Fin a → G} (hF : Continuous F) (k : ℕ) :
    Continuous fun y => ext1 (F y) k := by
  unfold ext1
  split_ifs
  · exact (continuous_apply _).comp hF
  · exact continuous_const

theorem continuous_evalG_wordG {L T : ℕ} {H : Y → Fin (T + 1) → Fin L → G} {v : Y → Fin T → G}
    {P : Y → Fin T × Fin L → G} (hH : Continuous H) (hv : Continuous v) (hP : Continuous P) :
    Continuous fun y => evalG (wordG (H y) (v y)) (P y) := by
  simp only [evalG_wordG]
  have hP' : Continuous fun y => fun t x => P y (t, x) :=
    continuous_pi fun t => continuous_pi fun x => (continuous_apply (t, x)).comp hP
  have hrow : ∀ t, Continuous fun y =>
      Qn (ext2 (H y) t) (ext2 (fun t x => P y (t, x)) t) L * ext1 (v y) t := fun t =>
    (continuous_Qn (continuous_ext2 hH t) (continuous_ext2 hP' t) L).mul (continuous_ext1 hv t)
  exact (continuous_oprod hrow T).mul (continuous_oprod (continuous_ext1 hv) T).inv

end Continuity

section SUN

variable {N : ℕ} {ι : Type*}

/-- Turn a word with constants in `SU N` into a word with matrix constants. -/
def toMatW (ℓ : List (SU N ⊕ ι)) : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι) :=
  ℓ.map (Sum.map (fun g : SU N => (g : Matrix (Fin N) (Fin N) ℂ)) id)

theorem evalW_toMatW (ℓ : List (SU N ⊕ ι)) (P : ι → SU N) :
    evalW (toMatW ℓ) (fun j => ((P j : SU N) : Matrix (Fin N) (Fin N) ℂ)) =
      ((evalG ℓ P : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
  induction ℓ with
  | nil => simp [toMatW, evalG]
  | cons a ℓ ih =>
    simp only [toMatW, List.map_cons, evalW_cons, evalG_cons] at ih ⊢
    rw [ih]
    rcases a with g | j <;> simp

theorem varsW_toMatW (ℓ : List (SU N ⊕ ι)) : varsW (toMatW ℓ) = varsG ℓ := by
  induction ℓ with
  | nil => rfl
  | cons a ℓ ih =>
    simp only [toMatW, List.map_cons] at ih ⊢
    rcases a with g | j <;> simp [ih]

theorem evalW_smul_one (ℓ : List (Matrix (Fin N) (Fin N) ℂ ⊕ ι)) (c : ℂ) :
    evalW ℓ (fun _ => c • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      c ^ (varsW ℓ).length • evalW ℓ (fun _ => 1) := by
  induction ℓ with
  | nil => simp [varsW]
  | cons a ℓ ih =>
    rcases a with C | j
    · simp [ih]
    · simp [ih, smul_smul, pow_succ, mul_comm]

/-- **Non-abelian Wilson loop in two dimensions (SU(N), open rectangle).**
Under the Wilson-action lattice gauge measure on the open `L × T` rectangle,
`E[tr W] = N · w ^ (T·L)`, where `W` is the ordered product of the links around the
boundary and `w = E_ν[tr U] / N` is the one-plaquette mean of the normalised character. -/
theorem integral_trace_wilsonNA (hN : N ≠ 0) (β : ℝ) (L T : ℕ) :
    ∫ U, trace ((wilsonNA U : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(ym2 (haarSU N) β (reTr N) L T) =
      N * ((∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ)
        ∂(plaqDist (haarSU N) β (reTr N))) / N) ^ (T * L) := by
  set ν := plaqDist (haarSU N) β (reTr N) with hν
  set c := (∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ) ∂ν) / N with hc
  have : IsProbabilityMeasure ν := plaqDist_isProbability β continuous_reTr
  have hmean : meanMat ν = c • 1 := meanMat_plaqDist hN β
  have htr : Continuous fun g : SU N => trace (g : Matrix (Fin N) (Fin N) ℂ) :=
    continuous_subtypeVal.matrix_trace
  -- the plaquettes integrate out
  have hinner : ∀ (H : Fin (T + 1) → Fin L → SU N) (v : Fin T → SU N),
      ∫ P, trace ((evalG (wordG H v) P : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(Measure.pi fun _ : Fin T × Fin L => ν) = N * c ^ (T * L) := by
    intro H v
    have h := integral_trace_evalW ν c hmean (toMatW (wordG H v))
      (by rw [varsW_toMatW]; exact nodup_varsG_wordG H v)
    simp only [evalW_toMatW] at h
    rw [h, evalW_smul_one, varsW_toMatW, length_varsG_wordG]
    have h1 : evalW (toMatW (wordG H v)) (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
      have h2 := evalW_toMatW (wordG H v) (fun _ => (1 : SU N))
      simp only [OneMemClass.coe_one] at h2
      rw [h2, evalG_wordG_one]
      rfl
    rw [h1, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  -- the integrand in the coordinates of `skew2`
  set Φ : (Fin (T + 1) → Fin L → SU N) × (Fin T → SU N × (Fin L → SU N)) → ℂ :=
    fun p => trace ((evalG (wordG p.1 fun t => (p.2 t).1) fun j => (p.2 j.1).2 j.2 : SU N) :
      Matrix (Fin N) (Fin N) ℂ) with hΦ
  have hΦc : Continuous Φ := htr.comp (continuous_evalG_wordG continuous_fst
    (continuous_pi fun t => ((continuous_apply t).comp continuous_snd).fst)
    (continuous_pi fun j => (continuous_apply j.2).comp
      ((continuous_apply j.1).comp continuous_snd).snd))
  have hW : ∀ U : Field2 (SU N) L T,
      trace ((wilsonNA U : SU N) : Matrix (Fin N) (Fin N) ℂ) = Φ (skew2 U) := fun U => by
    rw [wilsonNA_eq_evalG]; rfl
  have hsk := skew2_measurePreserving (haarSU N) L T
  -- the row integral, for fixed horizontal links
  have hrowint : ∀ H : Fin (T + 1) → Fin L → SU N,
      ∫ w, Φ (H, w) ∂(Measure.pi fun _ : Fin T =>
        (haarSU N).prod (Measure.pi fun _ : Fin L => ν)) = N * c ^ (T * L) := by
    intro H
    set Ψ : (Fin T → SU N) × (Fin T → Fin L → SU N) → ℂ :=
      fun q => trace ((evalG (wordG H q.1) fun j => q.2 j.1 j.2 : SU N) :
        Matrix (Fin N) (Fin N) ℂ) with hΨ
    have hΨc : Continuous Ψ := htr.comp (continuous_evalG_wordG continuous_const continuous_fst
      (continuous_pi fun j => (continuous_apply j.2).comp
        ((continuous_apply j.1).comp continuous_snd)))
    have hmp := measurePreserving_arrowProdEquivProdArrow (SU N) (Fin L → SU N) (Fin T)
      (fun _ => haarSU N) (fun _ => Measure.pi fun _ : Fin L => ν)
    have hcur := measurePreserving_curry_pi (ι := Fin T) (κ := Fin L) ν
    calc ∫ w, Φ (H, w) ∂(Measure.pi fun _ : Fin T =>
          (haarSU N).prod (Measure.pi fun _ : Fin L => ν))
        = ∫ w, Ψ (MeasurableEquiv.arrowProdEquivProdArrow (SU N) (Fin L → SU N) (Fin T) w)
          ∂(Measure.pi fun _ : Fin T => (haarSU N).prod (Measure.pi fun _ : Fin L => ν)) := rfl
      _ = ∫ q, Ψ q ∂((Measure.pi fun _ : Fin T => haarSU N).prod
          (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L => ν)) := hmp.integral_comp' Ψ
      _ = ∫ v, ∫ Pc, Ψ (v, Pc) ∂(Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin L => ν)
          ∂(Measure.pi fun _ : Fin T => haarSU N) :=
        integral_prod Ψ (hΨc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      _ = ∫ v, (N * c ^ (T * L) : ℂ) ∂(Measure.pi fun _ : Fin T => haarSU N) := by
        congr 1
        funext v
        rw [← hcur.integral_comp' (fun Pc => Ψ (v, Pc))]
        exact hinner H v
      _ = N * c ^ (T * L) := by simp
  calc ∫ U, trace ((wilsonNA U : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(ym2 (haarSU N) β (reTr N) L T)
      = ∫ U, Φ (skew2 U) ∂(ym2 (haarSU N) β (reTr N) L T) := by simp only [hW]
    _ = ∫ p, Φ p ∂((ym2 (haarSU N) β (reTr N) L T).map skew2) :=
        (integral_map hsk.measurable.aemeasurable hΦc.aestronglyMeasurable).symm
    _ = ∫ p, Φ p ∂((Measure.pi fun _ => Measure.pi fun _ => haarSU N).prod
          (Measure.pi fun _ : Fin T => (haarSU N).prod (Measure.pi fun _ : Fin L => ν))) := by
        rw [ym2_map_skew2 (haarSU N) β continuous_reTr L T]
    _ = ∫ H, ∫ w, Φ (H, w) ∂(Measure.pi fun _ : Fin T =>
          (haarSU N).prod (Measure.pi fun _ : Fin L => ν))
          ∂(Measure.pi fun _ => Measure.pi fun _ => haarSU N) :=
        integral_prod Φ (hΦc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = N * c ^ (T * L) := by simp only [hrowint]; simp

end SUN

end YangMills
