import DS5GateSource09
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem Unified
open Unified.Local16.Strong (State)
open Unified.Local17.Physical (focus)
open DotCM.Mix (restore)
open scoped NNReal ENNReal
namespace DS5.Gate09
set_option maxHeartbeats 1300000
variable {h k x : ℝ}

def lift (h k x : ℝ) (ν : State) : State :=
  ⟨restore h (k+1/2) x ν.toMeasure, by
    refine ⟨?_⟩
    rw [restore,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem lift_focus (hh : 0 < h) (k x : ℝ) (μ : State) : lift h k x (focus h k x μ) = μ := by
  apply FiniteMeasure.toMeasure_injective
  change ENNReal.ofReal (h^(k+1/2)) •
      (ENNReal.ofReal (h^(-k-1/2)) • μ.toMeasure.map (fun z => (z-x)/Real.sqrt h)).map
        (fun y => x + Real.sqrt h*y) = μ.toMeasure
  have e : (fun y => x + Real.sqrt h*y) ∘ (fun z => (z-x)/Real.sqrt h) = id := by
    funext y
    simp only [Function.comp_apply,id_eq,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne']
    ring
  rw [Measure.map_smul,Measure.map_map (by fun_prop) (by fun_prop),e,Measure.map_id,
    smul_smul,← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hh _).le,
    ← Real.rpow_add hh,show k+1/2+(-k-1/2)=0 by ring,Real.rpow_zero,ENNReal.ofReal_one,one_smul]
  exact (show Measurable (fun y => x + Real.sqrt h*y) by fun_prop).aemeasurable

theorem lift_add (h k x : ℝ) (μ ν : State) :
    lift h k x (μ+ν) = lift h k x μ + lift h k x ν := by
  apply FiniteMeasure.toMeasure_injective
  change restore h (k+1/2) x (μ+ν).toMeasure =
    restore h (k+1/2) x μ.toMeasure + restore h (k+1/2) x ν.toMeasure
  rw [FiniteMeasure.toMeasure_add,restore,Measure.map_add _ _ (by fun_prop),smul_add]
  rfl

theorem lift_difference (hh : 0 < h) {X Y U V Δ : State}
    (low : focus h k x X = U) (high : focus h k x Y = V) (split : V = U + Δ) :
    Y = X + lift h k x Δ := by
  rw [← lift_focus hh k x Y,high,split,lift_add,← low,lift_focus hh]

theorem lift_meas (h k x : ℝ) : Measurable (lift h k x) := by
  have mp := (Measure.measurable_map (fun y : ℝ => x + Real.sqrt h*y)
    (by fun_prop)).comp (show Measurable (fun ν : State => ν.toMeasure) from measurable_subtypeVal)
  have m : Measurable (fun ν : State => (lift h k x ν).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact measurable_const.mul ((Measure.measurable_coe hs).comp mp)
  exact m.subtype_mk

#print axioms lift_focus
#print axioms lift_add
#print axioms lift_difference
#print axioms lift_meas
end DS5.Gate09
