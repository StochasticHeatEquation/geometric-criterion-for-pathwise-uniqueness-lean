import Unified.Local18.NearMeasurable

/-! Remaining input for the canonical hit bounds. The near measure,
coefficient, integrability and cost are derived from solution data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

def WindowData (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (a b R d j C : ℝ) (g : HeatGrid) : Prop :=
  ∀ n, let I := Ioc 0 (stepTime n / 2)
       let Q := P.restrict (lives X a b R d j C g n)
       let T := (stepTime n / 2).toNNReal
       let Z := ∫ s in I, fullSlice P X a b R d j C g n s
       (∀ i, let l := probe (barrier d j C n) i
             LaplaceTest Q (backwardWindow X a b R n)
               (windowDrift X u a b R (d+j) j n l) T l (d+j)) ∧
       IntegrableOn (slice P X a b R d j C g n) I ∧
       IntegrableOn (fullSlice P X a b R d j C g n) I ∧
       ∃ V : Measure (ℝ × ℝ),
         (∀ᵐ z ∂V, 0 < z.1 ∧ z.1 ≤ stepTime n ∧ z.2 ∉ nearWindow a b R n) ∧
         Integrable (fun z => windowHeat (heatWindow a b R n) z.1 z.2) V ∧
         (∫ z, windowHeat (heatWindow a b R n) z.1 z.2 ∂V) ≤ Z ∧
         (∫ s in I, slice P X a b R d j C g n s) ≤
           (∫ z, nearField X u a b R n z ∂nearLaw P X a b R d j C g n) + farMean a b R n V

theorem field_costs_of_window {u : Paths.Field Ω} {α : ℝ}
    (p : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    {a b R d j C : ℝ} {g : HeatGrid} (hr : 4 ≤ R) (hab : b-a = 1)
    (hd : 0 < d) (hj : 1 ≤ j) (hk : clockFactor d * nearPrice R (d+j) j ≤ C)
    (data : WindowData P X u a b R d j C g) : FieldCosts P X u a b R d j C g := by
  have hp := nearLength_pos hr
  have hx := floorHeat_pos
  refine ⟨nearPrice R (d+j) j, by unfold nearPrice; positivity, hk, ?_⟩
  intro n
  obtain ⟨tests,hi,hz,V,sv,iv,mv,split⟩ := data n
  have mw := near_weight_meas h.adapted h.cadlag a b R d j C g n
  have mf := field_meas h.predictable h.adapted h.cadlag a b R d j C g n
  have bound := near_mass p h.adapted h.initial h.fixed hr hab mw hz
  have finite : IsFiniteMeasure (nearLaw P X a b R d j C g n) :=
    ⟨bound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,hz,_,finite,nearField X u a b R n,V,near_field_nonneg mw hr u,mf.1,
    near_support mw,fun i => ⟨tests i,mf.2 _,near_drift _ X u hr hd hj mw (mf.2 _)⟩,
    ?_,sv,iv,mv,split⟩
  have nn (s) : 0 ≤ fullSlice P X a b R d j C g n s := by
    apply integral_nonneg
    intro ω
    unfold backwardWindow
    split_ifs
    · exact integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _
    exact measureReal_nonneg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg nn))

theorem window_steps {u : Paths.Field Ω} {α : ℝ}
    (p : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    {a b R d j C : ℝ} {g : HeatGrid} (hr : 4 ≤ R) (hab : b-a = 1)
    (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (wide : Real.exp (-(R^2)/32) ≤ smallFee d)
    (hk : clockFactor d * nearPrice R (d+j) j ≤ C)
    (data : WindowData P X u a b R d j C g) : Nonempty (ThermalSteps P X a b R d j C) :=
  steps_of_poles p h.adapted h.initial h.fixed hd hj hc ⟨by linarith,wide⟩
    (costs_of_test p h.adapted h.initial h.fixed hc
      (field_costs_of_window p h hr hab hd hj hk data))

end Unified.Local18
