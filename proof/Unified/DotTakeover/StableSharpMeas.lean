import Unified.DotTakeover.StableAtomLimit
import Unified.DotTakeover.NGL.Actual
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableSharpMeas
open Unified.Theory09 Unified.NG Unified.NGL StableCylinder StableGrowth StableMeasureFour StableAtomLimit
open Unified.DotTakeover.ShapeGenerator Unified.DotTakeover.ShapeTransform
open _root_.Theory05.Walsh.Grid
open Polynomial

theorem readThree_move_general_cont (c : ℝ) {h : ℝ} (hh : 0 < h) (k x y : ℝ)
    (ρ : FiniteMeasure ℝ) {K : ℝ → ℝ → ℝ} (hK : Good K) :
    Continuous (fun b => readThree (Theory09.weight h k x) (profile c h k x)
      (weightedKernel h k x K) (move ρ y b)) := by
  let ν := physLaw h k x (ρ:Measure ℝ)
  let _ : IsFiniteMeasure ν := physLaw_finite hh k x _
  let w := Theory09.weight h k x y
  let r := fun b : ℝ => w * max b 0
  have hr (b : ℝ) : 0 ≤ r b := mul_nonneg (weight_nonneg hh k x y) (le_max_right _ _)
  have he (b : ℝ) : physLaw h k x (move ρ y b : Measure ℝ) = ν + atom (r b) y := by
    rw [show move ρ y b = move ρ y (max b 0) from move_max ρ y b]
    exact physLaw_atom hh k x (ρ:Measure ℝ) y (le_max_right _ _)
  have hg : Integrable (bellAt c h x) ν := Integrable.of_bound
    (Test.bellAt c h x).1.continuous.aestronglyMeasurable 1
      (.of_forall fun t => by rw [Real.norm_eq_abs]; exact bellAt_abs c h x t)
  have he' (b : ℝ) : readThree (Theory09.weight h k x) (profile c h k x)
      (weightedKernel h k x K) (move ρ y b) =
      ![mass ν+r b,lin ν (bellAt c h x)+r b*bellAt c h x y,
        quad ν K+r b*lin ν (fun t => K t y)+r b*lin ν (K y)+(r b)^2*K y y] := by
    rw [readThree_physLaw c hh k x _ hK.1 (fun y z => by simpa only [Real.norm_eq_abs] using hK.2 y z),he]
    rw [mass_addAtom ν y (hr b),addAtom_integral ν hg y (hr b),quad_addAtom ν hK.1 hK.2 y (hr b)]
  simp_rw [he']
  have hrc : Continuous r := by unfold r; fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun b => mass ν+r b)
    exact continuous_const.add hrc
  · change Continuous (fun b => lin ν (bellAt c h x)+r b*bellAt c h x y)
    exact continuous_const.add (hrc.mul continuous_const)
  · change Continuous (fun b => quad ν K+r b*lin ν (fun t => K t y)+r b*lin ν (K y)+(r b)^2*K y y)
    exact (((continuous_const.add (hrc.mul continuous_const)).add (hrc.mul continuous_const)).add
      ((hrc.pow 2).mul continuous_const))

theorem physicalRemainder_general_meas {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (c : ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ)
    {K : ℝ → ℝ → ℝ} (hK : Good K) (i : Fin 4) (ρ : FiniteMeasure ℝ) (y : ℝ) :
    Measurable (physicalRemainder (shapeValue (Bsharp x₀ β p) i c h k x K) ρ y) := by
  have hcont := readThree_move_general_cont c hh k x y ρ hK
  have hm := (four_Bsharp_meas hx hβ p i).comp hcont.measurable
  exact (hm.sub measurable_const).sub (measurable_id.mul measurable_const)

#print axioms readThree_move_general_cont
#print axioms physicalRemainder_general_meas
end Unified.DotTakeover.StableSharpMeas
