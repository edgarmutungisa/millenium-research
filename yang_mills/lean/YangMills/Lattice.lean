/-
Copyright (c) 2026 Mutungisa Edgar. All rights reserved.
Author: Mutungisa Edgar

# Lattice gauge theory on a finite periodic lattice

Definitions follow the standard textbook setting (Wilson 1974; Gattringer and Lang 2010, Ch. 2):

* the lattice is the discrete torus `(ℤ/Lℤ)^d`;
* a gauge field assigns a group element `U x μ` to the link from `x` to `x + e_μ`;
* the plaquette is the ordered product around the elementary square in the `(μ, ν)` plane;
* a gauge transformation `g : sites → G` acts by `U x μ ↦ g x * U x μ * (g (x + e_μ))⁻¹`;
* the Wilson action is `β * Σ_x Σ_{μ<ν} (1 - f (U_p))` for a real class function `f`
  (for `SU(N)`, `f U = Re tr U / N`; see `YangMills/SUN.lean`).

Main result: `wilsonAction_gaugeTransform`, gauge invariance of the Wilson action.
-/
import Mathlib

namespace YangMills

open Finset

variable {d L : ℕ} {G : Type*}

/-- The sites of the periodic lattice `(ℤ/Lℤ)^d`. -/
abbrev Site (d L : ℕ) := Fin d → ZMod L

/-- The unit vector in direction `μ`. -/
def unitVec (μ : Fin d) : Site d L := Pi.single μ 1

/-- The neighbouring site `x + e_μ` (indices taken mod `L`). -/
def Site.step (x : Site d L) (μ : Fin d) : Site d L := x + unitVec μ

/-- Moving in direction `μ` then `ν` lands on the same site as `ν` then `μ`. -/
theorem Site.step_comm (x : Site d L) (μ ν : Fin d) :
    (x.step μ).step ν = (x.step ν).step μ := by
  simp only [Site.step]
  abel

/-- A gauge field: one group element for each oriented link `(x, μ)`. -/
abbrev GaugeField (d L : ℕ) (G : Type*) := Site d L → Fin d → G

/-- A gauge transformation: one group element for each site. -/
abbrev GaugeTransformation (d L : ℕ) (G : Type*) := Site d L → G

variable [Group G]

/-- The plaquette variable `U_μ(x) U_ν(x+μ) U_μ(x+ν)⁻¹ U_ν(x)⁻¹`. -/
def plaquette (U : GaugeField d L G) (x : Site d L) (μ ν : Fin d) : G :=
  U x μ * U (x.step μ) ν * (U (x.step ν) μ)⁻¹ * (U x ν)⁻¹

/-- The action of a gauge transformation on a gauge field. -/
def gaugeTransform (g : GaugeTransformation d L G) (U : GaugeField d L G) : GaugeField d L G :=
  fun x μ => g x * U x μ * (g (x.step μ))⁻¹

/-- Under a gauge transformation the plaquette is conjugated by the group element at its corner. -/
theorem plaquette_gaugeTransform (g : GaugeTransformation d L G) (U : GaugeField d L G)
    (x : Site d L) (μ ν : Fin d) :
    plaquette (gaugeTransform g U) x μ ν = g x * plaquette U x μ ν * (g x)⁻¹ := by
  simp only [plaquette, gaugeTransform, Site.step_comm x ν μ]
  group

/-- A real function on `G` that is unchanged by conjugation, such as `Re tr` on a matrix group. -/
def IsClassFunction (f : G → ℝ) : Prop := ∀ g h : G, f (g * h * g⁻¹) = f h

/-- The ordered pairs of directions `μ < ν`, one for each plaquette orientation. -/
def planes (d : ℕ) : Finset (Fin d × Fin d) := univ.filter fun p => p.1 < p.2

/-- Every plaquette of the trivial field `U = 1` is the identity. -/
theorem plaquette_one (x : Site d L) (μ ν : Fin d) :
    plaquette (fun _ _ => (1 : G)) x μ ν = 1 := by
  simp [plaquette]

variable [NeZero L]

/-- The Wilson action `β * Σ_x Σ_{μ<ν} (1 - f(U_p))`. Adding the constant `1` to each term does not
change the probability measure `exp(-S)/Z`, and makes the action vanish at `U = 1`. -/
noncomputable def wilsonAction (f : G → ℝ) (β : ℝ) (U : GaugeField d L G) : ℝ :=
  β * ∑ x : Site d L, ∑ p ∈ planes d, (1 - f (plaquette U x p.1 p.2))

/-- **Gauge invariance of the Wilson action.** For any class function `f`, any coupling `β`, any
gauge field `U` and any gauge transformation `g`, the action of the transformed field equals the
action of the original field. -/
theorem wilsonAction_gaugeTransform {f : G → ℝ} (hf : IsClassFunction f) (β : ℝ)
    (g : GaugeTransformation d L G) (U : GaugeField d L G) :
    wilsonAction f β (gaugeTransform g U) = wilsonAction f β U := by
  unfold IsClassFunction at hf
  simp only [wilsonAction, plaquette_gaugeTransform, hf]

/-- If `f 1 = 1` the Wilson action of the trivial field is zero. -/
theorem wilsonAction_one {f : G → ℝ} (hf1 : f 1 = 1) (β : ℝ) :
    wilsonAction f β (fun (_ : Site d L) (_ : Fin d) => (1 : G)) = 0 := by
  simp [wilsonAction, plaquette_one, hf1]

/-- If `f ≤ 1` everywhere and `β ≥ 0`, the Wilson action is non-negative. -/
theorem wilsonAction_nonneg {f : G → ℝ} (hf : ∀ h, f h ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (U : GaugeField d L G) : 0 ≤ wilsonAction f β U := by
  unfold wilsonAction
  refine mul_nonneg hβ (sum_nonneg fun x _ => sum_nonneg fun p _ => ?_)
  linarith [hf (plaquette U x p.1 p.2)]

end YangMills
