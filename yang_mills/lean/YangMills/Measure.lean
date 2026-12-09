/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# The lattice Yang-Mills measure on a finite periodic lattice

For the gauge group `SU(N)` on the lattice `(ℤ/Lℤ)^d`:

* `haarSU N` is the normalised Haar measure on `SU(N)` (total mass 1), using the compactness
  proved in `YangMills/Compact.lean`;
* `linkMeasure` is the product of independent Haar measures, one for each link;
* `boltzmann N β U = exp(-S(U))`, with `S` the SU(N) Wilson action;
* `partitionFunction = ∫ exp(-S) d(product Haar)`;
* `yangMillsMeasure = Z⁻¹ · exp(-S) · (product Haar)`.

Main results:
* `continuous_wilsonActionSU`, so the action and the Boltzmann weight are measurable;
* `abs_wilsonActionSU_le`: `|S(U)| ≤ 2 |β| · (number of plaquettes)`;
* `partitionFunction_pos`, `partitionFunction_ne_top`: `0 < Z < ∞` for every real `β`;
* `yangMillsMeasure_isProbability`: the lattice Yang-Mills measure is a probability measure.
-/
import YangMills.Compact

namespace YangMills

open MeasureTheory TopologicalSpace Finset
open scoped ENNReal

variable {N : ℕ}

/-! ### Measurable structure and Haar measure on SU(N) -/

instance : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))

instance : SecondCountableTopology (SU N) := TopologicalSpace.Subtype.secondCountableTopology _

noncomputable instance : MeasurableSpace (SU N) := borel (SU N)

instance : BorelSpace (SU N) := ⟨rfl⟩

/-- The normalised Haar measure on `SU(N)`. -/
noncomputable def haarSU (N : ℕ) : Measure (SU N) := Measure.haarMeasure ⊤

instance : (haarSU N).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

instance : IsProbabilityMeasure (haarSU N) :=
  ⟨by simpa [haarSU] using (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (SU N))))⟩

/-! ### Continuity and bounds for the Wilson action -/

theorem continuous_reTr : Continuous (reTr N) := by
  unfold reTr
  exact (Complex.continuous_re.comp
    ((continuous_subtypeVal).matrix_trace)).div_const _

variable {d L : ℕ} [NeZero L]

omit [NeZero L] in
theorem continuous_plaquette (x : Site d L) (μ ν : Fin d) :
    Continuous fun U : GaugeField d L (SU N) => plaquette U x μ ν := by
  unfold plaquette
  have h : ∀ (y : Site d L) (ρ : Fin d),
      Continuous fun U : GaugeField d L (SU N) => U y ρ :=
    fun y ρ => (continuous_apply ρ).comp (continuous_apply y)
  exact (((h x μ).mul (h _ ν)).mul (h _ μ).inv).mul (h x ν).inv

/-- **The SU(N) Wilson action is a continuous function of the gauge field.** -/
theorem continuous_wilsonActionSU (β : ℝ) :
    Continuous (wilsonActionSU (d := d) (L := L) N β) := by
  unfold wilsonActionSU wilsonAction
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_)
  exact continuous_const.sub (continuous_reTr.comp (continuous_plaquette x p.1 p.2))

/-- The number of plaquettes of the lattice: sites times planes `μ < ν`. -/
def numPlaquettes (d L : ℕ) [NeZero L] : ℕ := Fintype.card (Site d L) * (planes d).card

/-- **Bound on the action.** `|S(U)| ≤ 2 |β| · (number of plaquettes)` for every gauge field. -/
theorem abs_wilsonActionSU_le (β : ℝ) (U : GaugeField d L (SU N)) :
    |wilsonActionSU N β U| ≤ 2 * |β| * numPlaquettes d L := by
  unfold wilsonActionSU wilsonAction numPlaquettes
  have hterm : ∀ x : Site d L, ∀ p ∈ planes d, |1 - reTr N (plaquette U x p.1 p.2)| ≤ 2 := by
    intro x p _
    have := abs_le.mp (abs_reTr_le_one (plaquette U x p.1 p.2))
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hsum : |∑ x : Site d L, ∑ p ∈ planes d, (1 - reTr N (plaquette U x p.1 p.2))|
      ≤ Fintype.card (Site d L) * ((planes d).card * 2) := by
    calc _ ≤ ∑ x : Site d L, |∑ p ∈ planes d, (1 - reTr N (plaquette U x p.1 p.2))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site d L, ((planes d).card * 2 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc _ ≤ ∑ p ∈ planes d, |1 - reTr N (plaquette U x p.1 p.2)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p ∈ planes d, (2 : ℝ) := Finset.sum_le_sum (hterm x)
              _ = (planes d).card * 2 := by simp
      _ = _ := by simp
  rw [abs_mul]
  calc |β| * |∑ x : Site d L, ∑ p ∈ planes d, (1 - reTr N (plaquette U x p.1 p.2))|
      ≤ |β| * (Fintype.card (Site d L) * ((planes d).card * 2)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg β)
    _ = 2 * |β| * ↑(Fintype.card (Site d L) * (planes d).card) := by push_cast; ring

/-! ### The measure -/

/-- Independent Haar measure on every link. -/
noncomputable def linkMeasure (d L N : ℕ) [NeZero L] : Measure (GaugeField d L (SU N)) :=
  Measure.pi fun _ : Site d L => Measure.pi fun _ : Fin d => haarSU N

instance (d L N : ℕ) [NeZero L] : IsProbabilityMeasure (linkMeasure d L N) := by
  unfold linkMeasure; infer_instance

/-- The Boltzmann weight `exp(-S(U))`. -/
noncomputable def boltzmann (d L N : ℕ) [NeZero L] (β : ℝ) (U : GaugeField d L (SU N)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-wilsonActionSU N β U))

/-- The partition function `Z = ∫ exp(-S) d(product Haar)`. -/
noncomputable def partitionFunction (d L N : ℕ) [NeZero L] (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ U, boltzmann d L N β U ∂linkMeasure d L N

/-- The lattice Yang-Mills measure `Z⁻¹ exp(-S) d(product Haar)`. -/
noncomputable def yangMillsMeasure (d L N : ℕ) [NeZero L] (β : ℝ) :
    Measure (GaugeField d L (SU N)) :=
  (partitionFunction d L N β)⁻¹ • (linkMeasure d L N).withDensity (boltzmann d L N β)


theorem measurable_boltzmann (β : ℝ) : Measurable (boltzmann d L N β) :=
  (Real.continuous_exp.comp (continuous_wilsonActionSU β).neg).measurable.ennreal_ofReal

theorem boltzmann_ge (β : ℝ) (U : GaugeField d L (SU N)) :
    ENNReal.ofReal (Real.exp (-(2 * |β| * numPlaquettes d L))) ≤ boltzmann d L N β U := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have := abs_le.mp (abs_wilsonActionSU_le (N := N) β U)
  linarith [this.2]

theorem boltzmann_le (β : ℝ) (U : GaugeField d L (SU N)) :
    boltzmann d L N β U ≤ ENNReal.ofReal (Real.exp (2 * |β| * numPlaquettes d L)) := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have := abs_le.mp (abs_wilsonActionSU_le (N := N) β U)
  linarith [this.1]

/-- `Z > 0` for every real `β`. -/
theorem partitionFunction_pos (β : ℝ) : 0 < partitionFunction d L N β := by
  have h : ENNReal.ofReal (Real.exp (-(2 * |β| * numPlaquettes d L)))
      ≤ partitionFunction d L N β := by
    calc ENNReal.ofReal (Real.exp (-(2 * |β| * numPlaquettes d L)))
        = ∫⁻ _U, ENNReal.ofReal (Real.exp (-(2 * |β| * numPlaquettes d L))) ∂linkMeasure d L N := by
          simp
      _ ≤ _ := lintegral_mono fun U => boltzmann_ge β U
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) h

/-- `Z < ∞` for every real `β`. -/
theorem partitionFunction_ne_top (β : ℝ) : partitionFunction d L N β ≠ ∞ := by
  have h : partitionFunction d L N β ≤ ENNReal.ofReal (Real.exp (2 * |β| * numPlaquettes d L)) := by
    calc partitionFunction d L N β
        ≤ ∫⁻ _U, ENNReal.ofReal (Real.exp (2 * |β| * numPlaquettes d L)) ∂linkMeasure d L N :=
          lintegral_mono fun U => boltzmann_le β U
      _ = _ := by simp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- **The lattice Yang-Mills measure is a probability measure**, for every gauge group `SU(N)`,
every dimension `d`, every lattice size `L ≥ 1` and every real coupling `β`. -/
theorem yangMillsMeasure_isProbability (β : ℝ) :
    IsProbabilityMeasure (yangMillsMeasure d L N β) := by
  constructor
  rw [yangMillsMeasure, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (partitionFunction_pos β).ne' (partitionFunction_ne_top β)

end YangMills
