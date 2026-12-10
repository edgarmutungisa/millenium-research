/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Joint law of horizontal links, first vertical links and plaquettes (2D, free boundary)

`ym2_map_skew2`: under the two-dimensional lattice gauge theory measure on the open `L × T`
rectangle, the horizontal links `H`, the left-most vertical links `V t 0`, and the plaquettes
are all independent: `H` and `V · 0` are Haar distributed and every plaquette has the
one-plaquette law. This strengthens Theorem D (`ym2_map_plaq2`), and is what the non-abelian
Wilson loop computation needs.
-/
import YangMills.TwoD

namespace YangMills

open MeasureTheory Measure Set Function
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

/-- The change of variables `U ↦ (H, (V t 0, plaquettes of row t)ₜ)`. -/
def skew2 {L T : ℕ} (U : Field2 G L T) :
    (Fin (T + 1) → Fin L → G) × (Fin T → G × (Fin L → G)) :=
  (U.1, fun t => chainMap L (fun x => U.1 t.castSucc x) (fun x => (U.1 t.succ x)⁻¹) (U.2 t))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem skew2_snd_snd {L T : ℕ} (U : Field2 G L T) (t : Fin T) :
    ((skew2 U).2 t).2 = plaq2 U t := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem skew2_snd_fst {L T : ℕ} (U : Field2 G L T) (t : Fin T) :
    ((skew2 U).2 t).1 = U.2 t 0 := rfl

theorem skew2_measurePreserving (L T : ℕ) :
    MeasurePreserving (skew2 (G := G) (L := L) (T := T)) (linkMeasure2 μ L T)
      ((Measure.pi fun _ => Measure.pi fun _ => μ).prod
        (Measure.pi fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L => μ))) := by
  set a : (Fin (T + 1) → Fin L → G) → Fin T → Fin L → G := fun H t x => H t.castSucc x
  set c : (Fin (T + 1) → Fin L → G) → Fin T → Fin L → G := fun H t x => (H t.succ x)⁻¹
  have hrow : ∀ H, MeasurePreserving (fun (V : Fin T → Fin (L + 1) → G) t =>
      chainMap L (a H t) (c H t) (V t)) (Measure.pi fun _ => Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ.prod (Measure.pi fun _ => μ)) := fun H =>
    measurePreserving_pi _ _ fun t => chainMap_measurePreserving μ L (a H t) (c H t)
  refine (MeasurePreserving.id _).skew_product
    (g := fun H (V : Fin T → Fin (L + 1) → G) t => chainMap L (a H t) (c H t) (V t)) ?_
    (ae_of_all _ fun H => (hrow H).map_eq)
  refine measurable_pi_iff.mpr fun t => ?_
  simp only [chainMap, a, c]
  refine Measurable.prodMk ?_ (measurable_pi_iff.mpr fun k => ?_)
  · exact (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp measurable_snd)
  · have h1 : Measurable fun p : (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G) =>
        p.1 t.castSucc k := (measurable_pi_apply k).comp
          ((measurable_pi_apply _).comp measurable_fst)
    have h2 : Measurable fun p : (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G) =>
        p.2 t k.succ := (measurable_pi_apply _).comp ((measurable_pi_apply t).comp measurable_snd)
    have h3 : Measurable fun p : (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G) =>
        p.1 t.succ k := (measurable_pi_apply k).comp
          ((measurable_pi_apply _).comp measurable_fst)
    have h4 : Measurable fun p : (Fin (T + 1) → Fin L → G) × (Fin T → Fin (L + 1) → G) =>
        p.2 t k.castSucc := (measurable_pi_apply _).comp
          ((measurable_pi_apply t).comp measurable_snd)
    exact ((h1.mul h2).mul h3.inv).mul h4.inv

/-- **Joint law.** Under the 2D measure, `skew2 U = (H, (V t 0, row t of plaquettes)ₜ)` has
independent components: Haar for `H` and for each `V t 0`, the one-plaquette law for each
plaquette. -/
theorem ym2_map_skew2 (β : ℝ) {f : G → ℝ} (hf : Continuous f) (L T : ℕ) :
    (ym2 μ β f L T).map skew2 = (Measure.pi fun _ => Measure.pi fun _ => μ).prod
      (Measure.pi fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L => plaqDist μ β f)) := by
  have hwt := measurable_wt (G := G) β hf
  set z := ∫⁻ g, wt β f g ∂μ with hz
  have hz0 : z ≠ 0 := lintegral_wt_ne_zero β hf
  have hzt : z ≠ ∞ := lintegral_wt_ne_top β hf
  have : IsFiniteMeasure (μ.withDensity (wt β f)) := isFiniteMeasure_withDensity hzt
  have hsk := skew2_measurePreserving μ L T
  -- densities
  set g1 : (Fin L → G) → ℝ≥0∞ := fun p => ∏ x, wt β f (p x) with hg1
  have hg1m : Measurable g1 := Finset.measurable_prod _ fun x _ => hwt.comp (measurable_pi_apply x)
  set g2 : G × (Fin L → G) → ℝ≥0∞ := fun q => g1 q.2 with hg2
  have hg2m : Measurable g2 := hg1m.comp measurable_snd
  set g3 : (Fin T → G × (Fin L → G)) → ℝ≥0∞ := fun w => ∏ t, g2 (w t) with hg3
  have hg3m : Measurable g3 := Finset.measurable_prod _ fun t _ => hg2m.comp (measurable_pi_apply t)
  set ρ : (Fin (T + 1) → Fin L → G) × (Fin T → G × (Fin L → G)) → ℝ≥0∞ := fun p => g3 p.2
  have hρm : Measurable ρ := hg3m.comp measurable_snd
  have hinner : (Measure.pi fun _ : Fin L => μ).withDensity g1 =
      Measure.pi fun _ : Fin L => μ.withDensity (wt β f) :=
    pi_withDensity_prod (fun _ => μ) (fun _ => wt β f) (fun _ => hwt) (fun _ => hzt)
  have hg1fin : ∫⁻ p, g1 p ∂(Measure.pi fun _ : Fin L => μ) ≠ ∞ := by
    have := congrArg (fun ν : Measure (Fin L → G) => ν univ) hinner
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this, Measure.pi_univ]
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.prod_ne_top fun _ _ => hzt
  have hrow : (μ.prod (Measure.pi fun _ : Fin L => μ)).withDensity g2 =
      μ.prod (Measure.pi fun _ : Fin L => μ.withDensity (wt β f)) := by
    rw [← hinner, prod_withDensity_right hg1m]
  have hg2fin : ∫⁻ q, g2 q ∂(μ.prod (Measure.pi fun _ : Fin L => μ)) ≠ ∞ := by
    rw [lintegral_prod _ hg2m.aemeasurable]
    simpa [hg2, lintegral_const] using hg1fin
  have houter : (Measure.pi fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L => μ)).withDensity
      g3 = Measure.pi fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L =>
        μ.withDensity (wt β f)) := by
    rw [← hrow]
    exact pi_withDensity_prod _ (fun _ => g2) (fun _ => hg2m) (fun _ => hg2fin)
  have hall : ((Measure.pi fun _ => Measure.pi fun _ => μ).prod
      (Measure.pi fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L => μ))).withDensity ρ =
      (Measure.pi fun _ : Fin (T + 1) => Measure.pi fun _ : Fin L => μ).prod
        (Measure.pi fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L =>
          μ.withDensity (wt β f))) := by
    rw [← houter, prod_withDensity_right hg3m]
  -- the partition function
  have hZ : partition2 μ β f L T = (z ^ L) ^ T := by
    have h1 : partition2 μ β f L T = ∫⁻ p, ρ p ∂((Measure.pi fun _ => Measure.pi fun _ => μ).prod
        (Measure.pi fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L => μ))) :=
      hsk.lintegral_comp hρm
    have h2 := congrArg (fun ν : Measure ((Fin (T + 1) → Fin L → G) × (Fin T → G ×
      (Fin L → G))) => ν univ) hall
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    rw [h1, h2, ← univ_prod_univ, prod_prod, measure_univ, one_mul, Measure.pi_univ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← univ_prod_univ, prod_prod,
      measure_univ, one_mul, Measure.pi_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  -- push forward
  have hmap : (ym2 μ β f L T).map skew2 = ((z ^ L) ^ T)⁻¹ •
      (Measure.pi fun _ : Fin (T + 1) => Measure.pi fun _ : Fin L => μ).prod
        (Measure.pi fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L =>
          μ.withDensity (wt β f))) := by
    rw [ym2, Measure.map_smul, hZ]
    · congr 1
      rw [show weight2 β f = ρ ∘ skew2 from rfl, map_withDensity_comp _ hsk.measurable hρm,
        hsk.map_eq, hall]
    · exact hsk.measurable.aemeasurable
  -- move the scalar inside
  set c : NNReal := z⁻¹.toNNReal
  have hc : (c : ℝ≥0∞) = z⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hz0)
  have hpd : plaqDist μ β f = c • μ.withDensity (wt β f) := by
    rw [plaqDist, ← hz, ← hc, ENNReal.smul_def]
  have : IsFiniteMeasure (Measure.pi fun _ : Fin L => μ.withDensity (wt β f)) := inferInstance
  have e1 : Measure.pi (fun _ : Fin L => plaqDist μ β f) =
      (c ^ L) • Measure.pi fun _ : Fin L => μ.withDensity (wt β f) := by
    rw [hpd, pi_smul_const (fun _ : Fin L => μ.withDensity (wt β f)) c, Fintype.card_fin,
      ENNReal.smul_def, ENNReal.coe_pow]
  have e2 : μ.prod (Measure.pi fun _ : Fin L => plaqDist μ β f) =
      (c ^ L) • μ.prod (Measure.pi fun _ : Fin L => μ.withDensity (wt β f)) := by
    rw [e1, ENNReal.smul_def, prod_smul_right, ← ENNReal.smul_def]
  have e3 : Measure.pi (fun _ : Fin T => μ.prod (Measure.pi fun _ : Fin L => plaqDist μ β f)) =
      ((c ^ L) ^ T) • Measure.pi fun _ : Fin T =>
        μ.prod (Measure.pi fun _ : Fin L => μ.withDensity (wt β f)) := by
    simp only [e2]
    rw [pi_smul_const _ (c ^ L), Fintype.card_fin, ENNReal.smul_def, ENNReal.coe_pow]
    push_cast; rfl
  rw [hmap, e3, ENNReal.smul_def, prod_smul_right]
  congr 1
  push_cast
  rw [hc, ENNReal.inv_pow, ENNReal.inv_pow]

end YangMills
