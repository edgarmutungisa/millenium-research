/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Rectangular Wilson loops inside a larger rectangle (2D, SU(N), free boundary)

For an `a × b` rectangle of plaquettes with lower left corner `(x0, t0)` inside the open
`L × T` lattice, `E[tr W] = N · w ^ (b·a)`, the same formula as for the outer boundary.

Method. `skewAt x0` records, row by row, the vertical link in column `x0` and the plaquettes.
By the row identity, `skewAt x0 = moveBase x0 ∘ skew2`, where `moveBase` multiplies the
column-`0` link on the left and right by elements that depend only on the horizontal links
and on the plaquettes of the same row. Haar measure is invariant under such two-sided
multiplication, so `skewAt x0` has the same independent joint law as `skew2`. The Wilson loop
of the sub-rectangle is then a word in its own plaquettes whose constants depend only on the
horizontal links and the column-`x0` links, and the plaquettes integrate out as before.
-/
import YangMills.AreaLawSU

namespace YangMills

open MeasureTheory Measure Set Function Matrix
open scoped ENNReal

section Algebra

variable {G : Type*} [Group G] {L T : ℕ}

/-- The sub-field on the `a × b` rectangle with lower left corner `(x0, t0)`. -/
def subField {a b x0 t0 : ℕ} (hx : x0 + a ≤ L) (ht : t0 + b ≤ T) (U : Field2 G L T) :
    Field2 G a b :=
  (fun t x => U.1 ⟨t0 + t, by have := t.isLt; omega⟩ ⟨x0 + x, by have := x.isLt; omega⟩,
   fun t x => U.2 ⟨t0 + t, by have := t.isLt; omega⟩ ⟨x0 + x, by have := x.isLt; omega⟩)

/-- Row by row: the vertical link in column `x0` and the row of plaquettes. -/
def skewAt (x0 : Fin (L + 1)) (U : Field2 G L T) :
    (Fin (T + 1) → Fin L → G) × (Fin T → G × (Fin L → G)) :=
  (U.1, fun t => (U.2 t x0, plaq2 U t))

/-- Left factor in `V t x0 = alphaAt · V t 0 · betaAt`. -/
def alphaAt (x0 : ℕ) (H : Fin (T + 1) → Fin L → G) (t : ℕ) (p : Fin L → G) : G :=
  (oprod (ext2 H t) x0)⁻¹ * Qn (ext2 H t) (ext1 p) x0

/-- Right factor in `V t x0 = alphaAt · V t 0 · betaAt`. -/
def betaAt (x0 : ℕ) (H : Fin (T + 1) → Fin L → G) (t : ℕ) : G := oprod (ext2 H (t + 1)) x0

/-- Move the base column of `skew2` from `0` to `x0`. -/
def moveBase (x0 : ℕ) (q : (Fin (T + 1) → Fin L → G) × (Fin T → G × (Fin L → G))) :
    (Fin (T + 1) → Fin L → G) × (Fin T → G × (Fin L → G)) :=
  (q.1, fun t => (alphaAt x0 q.1 t (q.2 t).2 * (q.2 t).1 * betaAt x0 q.1 t, (q.2 t).2))

theorem skewAt_eq (x0 : Fin (L + 1)) (U : Field2 G L T) :
    skewAt x0 U = moveBase x0 (skew2 U) := by
  refine Prod.ext rfl (funext fun t => Prod.ext ?_ rfl)
  show U.2 t x0 = alphaAt x0 U.1 t (plaq2 U t) * U.2 t 0 * betaAt x0 U.1 t
  have ht := t.isLt
  have hx := x0.isLt
  have h := row_identity (ext2 U.1 t) (ext2 U.1 (t + 1)) (ext2 U.2 t) (ext1 (plaq2 U t)) x0
    (fun k hk => by
      have h1 : (t : ℕ) < T + 1 := by omega
      have h2 : (t : ℕ) + 1 < T + 1 := by omega
      have hk' : k < L := by omega
      have h3 : k < L + 1 := by omega
      have h4 : k + 1 < L + 1 := by omega
      simp [ext1, ext2, ht, hk', h1, h2, h3, h4, plaq2, Fin.castSucc, Fin.succ, Fin.castAdd,
        Fin.castLE])
  have h1 : ext2 U.2 t x0 = U.2 t x0 := by simp [ext2, ht, hx]
  have h0 : ext2 U.2 t 0 = U.2 t 0 := by simp [ext2, ht]
  rw [← h1, h, h0, alphaAt, betaAt]

theorem evalG_map_var {ι κ : Type*} (ℓ : List (G ⊕ ι)) (e : ι → κ) (P : κ → G) :
    evalG (ℓ.map (Sum.map id e)) P = evalG ℓ (fun j => P (e j)) := by
  induction ℓ with
  | nil => rfl
  | cons a ℓ ih => rcases a with g | j <;> simp [ih]

omit [Group G] in
theorem varsG_map_var {ι κ : Type*} (ℓ : List (G ⊕ ι)) (e : ι → κ) :
    varsG (ℓ.map (Sum.map id e)) = (varsG ℓ).map e := by
  induction ℓ with
  | nil => rfl
  | cons a ℓ ih => rcases a with g | j <;> simp [ih]

end Algebra

section SUN

variable {N : ℕ}

theorem measurePreserving_twist {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {a b : Y → SU N} (ha : Measurable a) (hb : Measurable b) :
    MeasurePreserving (fun q : SU N × Y => (a q.2 * q.1 * b q.2, q.2))
      ((haarSU N).prod ν) ((haarSU N).prod ν) := by
  have h1 : MeasurePreserving Prod.swap ((haarSU N).prod ν) (ν.prod (haarSU N)) :=
    measurePreserving_swap
  have h2 : MeasurePreserving (fun q : Y × SU N => (id q.1, a q.1 * q.2 * b q.1))
      (ν.prod (haarSU N)) (ν.prod (haarSU N)) :=
    (MeasurePreserving.id ν).skew_product (g := fun y g => a y * g * b y)
      (((ha.comp measurable_fst).mul measurable_snd).mul (hb.comp measurable_fst))
      (ae_of_all _ fun y => ((measurePreserving_mul_right (haarSU N) (b y)).comp
        (measurePreserving_mul_left (haarSU N) (a y))).map_eq)
  have h3 : MeasurePreserving Prod.swap (ν.prod (haarSU N)) ((haarSU N).prod ν) :=
    measurePreserving_swap
  have hf : (fun q : SU N × Y => (a q.2 * q.1 * b q.2, q.2)) =
      Prod.swap ∘ (fun q : Y × SU N => (id q.1, a q.1 * q.2 * b q.1)) ∘ Prod.swap := rfl
  rw [hf]
  exact (h3.comp h2).comp h1

theorem moveBase_measurePreserving (ν : Measure (SU N)) [IsProbabilityMeasure ν]
    (L T x0 : ℕ) :
    MeasurePreserving (moveBase (L := L) (T := T) x0)
      ((Measure.pi fun _ => Measure.pi fun _ => haarSU N).prod
        (Measure.pi fun _ : Fin T => (haarSU N).prod (Measure.pi fun _ : Fin L => ν)))
      ((Measure.pi fun _ => Measure.pi fun _ => haarSU N).prod
        (Measure.pi fun _ : Fin T => (haarSU N).prod (Measure.pi fun _ : Fin L => ν))) := by
  have hα : ∀ t : ℕ, Continuous fun q : (Fin (T + 1) → Fin L → SU N) × (Fin L → SU N) =>
      alphaAt x0 q.1 t q.2 := fun t =>
    (continuous_oprod (fun k => continuous_ext2 continuous_fst t k) x0).inv.mul
      (continuous_Qn (fun k => continuous_ext2 continuous_fst t k)
        (fun k => continuous_ext1 continuous_snd k) x0)
  have hβ : ∀ t : ℕ, Continuous fun H : Fin (T + 1) → Fin L → SU N => betaAt x0 H t := fun t =>
    continuous_oprod (fun k => continuous_ext2 continuous_id (t + 1) k) x0
  refine (MeasurePreserving.id _).skew_product
    (g := fun H (w : Fin T → SU N × (Fin L → SU N)) (t : Fin T) =>
      (alphaAt x0 H t (w t).2 * (w t).1 * betaAt x0 H t, (w t).2)) ?_
    (ae_of_all _ fun H => (measurePreserving_pi _ _ fun (t : Fin T) =>
      measurePreserving_twist (Measure.pi fun _ : Fin L => ν)
        (a := fun p => alphaAt x0 H t p) (b := fun _ => betaAt x0 H t)
        ((hα t).comp (continuous_const.prodMk continuous_id)).measurable
        measurable_const).map_eq)
  refine Continuous.measurable (continuous_pi fun t => ?_)
  have hw : Continuous fun q : (Fin (T + 1) → Fin L → SU N) × (Fin T → SU N × (Fin L → SU N)) =>
      q.2 t := (continuous_apply t).comp continuous_snd
  exact ((((hα t).comp (continuous_fst.prodMk hw.snd)).mul hw.fst).mul
    ((hβ t).comp continuous_fst)).prodMk hw.snd

theorem ym2_map_skewAt (β : ℝ) (L T : ℕ) (x0 : Fin (L + 1)) :
    (ym2 (haarSU N) β (reTr N) L T).map (skewAt x0) =
      (Measure.pi fun _ => Measure.pi fun _ => haarSU N).prod
        (Measure.pi fun _ : Fin T => (haarSU N).prod
          (Measure.pi fun _ : Fin L => plaqDist (haarSU N) β (reTr N))) := by
  have : IsProbabilityMeasure (plaqDist (haarSU N) β (reTr N)) :=
    plaqDist_isProbability β continuous_reTr
  have hM := moveBase_measurePreserving (plaqDist (haarSU N) β (reTr N)) L T x0
  have hsk := skew2_measurePreserving (haarSU N) L T
  rw [show skewAt x0 = moveBase (x0 : ℕ) ∘ skew2 from funext (skewAt_eq x0),
    ← Measure.map_map hM.measurable hsk.measurable,
    ym2_map_skew2 (haarSU N) β continuous_reTr L T, hM.map_eq]

/-- **Wilson loop of an interior rectangle (SU(N), 2D, free boundary).** For the `a × b`
rectangle with lower left corner `(x0, t0)` inside the open `L × T` lattice,
`E[tr W] = N · w ^ (b·a)` with `w = E_ν[tr U] / N`. -/
theorem integral_trace_wilsonSub (hN : N ≠ 0) (β : ℝ) {L T a b x0 t0 : ℕ}
    (hx : x0 + a ≤ L) (ht : t0 + b ≤ T) :
    ∫ U, trace ((wilsonNA (subField hx ht U) : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(ym2 (haarSU N) β (reTr N) L T) =
      N * ((∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ)
        ∂(plaqDist (haarSU N) β (reTr N))) / N) ^ (b * a) := by
  set ν := plaqDist (haarSU N) β (reTr N) with hν
  set c := (∫ U, trace (U : Matrix (Fin N) (Fin N) ℂ) ∂ν) / N with hc
  have : IsProbabilityMeasure ν := plaqDist_isProbability β continuous_reTr
  have hmean : meanMat ν = c • 1 := meanMat_plaqDist hN β
  have htr : Continuous fun g : SU N => trace (g : Matrix (Fin N) (Fin N) ℂ) :=
    continuous_subtypeVal.matrix_trace
  -- index maps
  let iT : Fin b → Fin T := fun t => ⟨t0 + t, by have := t.isLt; omega⟩
  let iT1 : Fin (b + 1) → Fin (T + 1) := fun t => ⟨t0 + t, by have := t.isLt; omega⟩
  let iL : Fin a → Fin L := fun x => ⟨x0 + x, by have := x.isLt; omega⟩
  let emb : Fin b × Fin a → Fin T × Fin L := fun j => (iT j.1, iL j.2)
  have hemb : Injective emb := by
    intro j j' h
    simp only [emb, iT, iL, Prod.ext_iff, Fin.ext_iff] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let Hs : (Fin (T + 1) → Fin L → SU N) → Fin (b + 1) → Fin a → SU N :=
    fun H t x => H (iT1 t) (iL x)
  -- the plaquettes integrate out
  have hinner : ∀ (H : Fin (b + 1) → Fin a → SU N) (v : Fin b → SU N),
      ∫ P, trace ((evalG (wordG H v) fun j => P (emb j) : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(Measure.pi fun _ : Fin T × Fin L => ν) = N * c ^ (b * a) := by
    intro H v
    set ℓ := (wordG H v).map (Sum.map id emb) with hℓ
    have hrw : ∀ P : Fin T × Fin L → SU N,
        evalG (wordG H v) (fun j => P (emb j)) = evalG ℓ P := fun P =>
      (evalG_map_var _ _ _).symm
    simp only [hrw]
    have hvars : varsG ℓ = (varsG (wordG H v)).map emb := varsG_map_var _ _
    have h := integral_trace_evalW ν c hmean (toMatW ℓ)
      (by rw [varsW_toMatW, hvars]; exact (nodup_varsG_wordG H v).map hemb)
    simp only [evalW_toMatW] at h
    rw [h, evalW_smul_one, varsW_toMatW, hvars, List.length_map, length_varsG_wordG]
    have h1 : evalW (toMatW ℓ) (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
      have h2 := evalW_toMatW ℓ (fun _ => (1 : SU N))
      simp only [OneMemClass.coe_one] at h2
      rw [h2, hℓ, evalG_map_var, evalG_wordG_one]
      rfl
    rw [h1, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  -- the integrand in the coordinates of `skewAt`
  set Φ : (Fin (T + 1) → Fin L → SU N) × (Fin T → SU N × (Fin L → SU N)) → ℂ :=
    fun q => trace ((evalG (wordG (Hs q.1) fun t => (q.2 (iT t)).1)
      fun j => (q.2 (emb j).1).2 (emb j).2 : SU N) : Matrix (Fin N) (Fin N) ℂ) with hΦ
  have hHs : Continuous Hs := continuous_pi fun t => continuous_pi fun x =>
    (continuous_apply _).comp (continuous_apply _)
  have hΦc : Continuous Φ := htr.comp (continuous_evalG_wordG (hHs.comp continuous_fst)
    (continuous_pi fun t => ((continuous_apply (iT t)).comp continuous_snd).fst)
    (continuous_pi fun j => (continuous_apply (emb j).2).comp
      ((continuous_apply (emb j).1).comp continuous_snd).snd))
  set x0' : Fin (L + 1) := ⟨x0, by omega⟩
  have hW : ∀ U : Field2 (SU N) L T,
      trace ((wilsonNA (subField hx ht U) : SU N) : Matrix (Fin N) (Fin N) ℂ) =
        Φ (skewAt x0' U) := fun U => by
    rw [wilsonNA_eq_evalG]; rfl
  have hskm : Measurable (skewAt (G := SU N) (L := L) (T := T) x0') := by
    have hM := moveBase_measurePreserving ν L T x0
    have hsk := skew2_measurePreserving (haarSU N) L T
    rw [show skewAt x0' = moveBase x0 ∘ skew2 from funext (skewAt_eq x0')]
    exact hM.measurable.comp hsk.measurable
  -- the row integral, for fixed horizontal links
  have hrowint : ∀ H : Fin (T + 1) → Fin L → SU N,
      ∫ w, Φ (H, w) ∂(Measure.pi fun _ : Fin T =>
        (haarSU N).prod (Measure.pi fun _ : Fin L => ν)) = N * c ^ (b * a) := by
    intro H
    set Ψ : (Fin T → SU N) × (Fin T → Fin L → SU N) → ℂ :=
      fun q => trace ((evalG (wordG (Hs H) fun t => q.1 (iT t))
        fun j => q.2 (emb j).1 (emb j).2 : SU N) : Matrix (Fin N) (Fin N) ℂ) with hΨ
    have hΨc : Continuous Ψ := htr.comp (continuous_evalG_wordG continuous_const
      (continuous_pi fun t => (continuous_apply (iT t)).comp continuous_fst)
      (continuous_pi fun j => (continuous_apply (emb j).2).comp
        ((continuous_apply (emb j).1).comp continuous_snd)))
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
      _ = ∫ v, (N * c ^ (b * a) : ℂ) ∂(Measure.pi fun _ : Fin T => haarSU N) := by
        congr 1
        funext v
        rw [← hcur.integral_comp' (fun Pc => Ψ (v, Pc))]
        exact hinner (Hs H) (fun t => v (iT t))
      _ = N * c ^ (b * a) := by simp
  calc ∫ U, trace ((wilsonNA (subField hx ht U) : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(ym2 (haarSU N) β (reTr N) L T)
      = ∫ U, Φ (skewAt x0' U) ∂(ym2 (haarSU N) β (reTr N) L T) := by simp only [hW]
    _ = ∫ q, Φ q ∂((ym2 (haarSU N) β (reTr N) L T).map (skewAt x0')) :=
        (integral_map hskm.aemeasurable hΦc.aestronglyMeasurable).symm
    _ = ∫ q, Φ q ∂((Measure.pi fun _ => Measure.pi fun _ => haarSU N).prod
          (Measure.pi fun _ : Fin T => (haarSU N).prod (Measure.pi fun _ : Fin L => ν))) := by
        rw [ym2_map_skewAt β L T x0']
    _ = ∫ H, ∫ w, Φ (H, w) ∂(Measure.pi fun _ : Fin T =>
          (haarSU N).prod (Measure.pi fun _ : Fin L => ν))
          ∂(Measure.pi fun _ => Measure.pi fun _ => haarSU N) :=
        integral_prod Φ (hΦc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = N * c ^ (b * a) := by simp only [hrowint]; simp

/-- **Area law for interior rectangular loops** (2D SU(N), `N ≥ 2`, free boundary). -/
theorem area_law_SU_sub (hN : 2 ≤ N) (β : ℝ) {L T a b x0 t0 : ℕ}
    (hx : x0 + a ≤ L) (ht : t0 + b ≤ T) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ‖∫ U, trace ((wilsonNA (subField hx ht U) : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∂(ym2 (haarSU N) β (reTr N) L T)‖ = N * q ^ (b * a) := by
  refine ⟨_, norm_nonneg _, norm_plaqMean_SU_lt_one hN β, ?_⟩
  rw [integral_trace_wilsonSub (by omega) β hx ht, norm_mul, norm_pow, Complex.norm_natCast]

end SUN

end YangMills
