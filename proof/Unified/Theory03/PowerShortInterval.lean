import Unified.Theory03.PowerShortIntervalUnit
import Unified.Theory03.PowerShortIntervalScale

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace Unified.Theory03
open Local17.Physical Forward Theory08.ZoomHeat

universe v
variable {K : Law} {α γ k b s t : ℝ}

/-- Transform only one fixed-time law. The interval on the left is
contained in [s,s+√b], the exact preimage of the unit event. -/
theorem power_cell_event [∀ t, IsMarkovKernel (K t)] (sc : scaling K k)
    (hb : 0 < b) (ht : t-s ≤ Real.sqrt b) (ξ : FM) :
    (K b.toNNReal ξ).real {ν : FM | 0 < ν.toMeasure (Icc s t)} ≤
      (K 1 (state ξ b k s)).real {ν : FM | 0 < ν.toMeasure (Icc 0 1)} := by
  have he := sc b b s hb hb.le le_rfl ξ
  rw [div_self hb.ne', Real.toNNReal_one] at he
  change _ ≤ (K 1 (focus b k s ξ)).real _
  rw [← he, measureReal_def, measureReal_def, Measure.map_apply (focus_meas b k s)
    (measurable_occupied measurableSet_Icc)]
  have eq : focus b k s ⁻¹' {ν : FM | 0 < ν.toMeasure (Icc 0 1)} =
      {ν : FM | 0 < ν.toMeasure (Icc s (s + Real.sqrt b))} :=
    power_cell_preimage hb k s
  rw [eq]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ν hν
  exact lt_of_lt_of_le hν (measure_mono (Icc_subset_Icc le_rfl (by linarith)))

/-- The two single-solution branches of difference-survival, for arbitrary
positive lags. D and R do not depend on the lag, start or interval. -/
theorem power_short_interval (actual : actualLaw.{v} K α γ) :
    ∃ D R : ℝ, 0 < D ∧ 4 ≤ R ∧ ∀ b : ℝ, 0 < b → ∀ ξ : FM,
      ShortGapSurvival (K b.toNNReal) ξ b (powerIndex α γ) D R := by
  have : ∀ t, IsMarkovKernel (K t) := by
    rcases actual with ⟨_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩ <;> intro t <;> infer_instance
  obtain ⟨D,R,hD,hR,unit⟩ := power_unit_survival actual
  refine ⟨D,R+1,hD,by linarith,?_⟩
  intro b hb ξ s t hst hw
  let k := powerIndex α γ
  have hs := power_cell_event (actual_scaling actual) hb hw ξ
  have hu := unit (state ξ b k s) 0 1 (by norm_num)
  apply (hs.trans hu).trans
  rw [gapPair_indicator ξ b isOpen_Ioo.add_left.measurableSet,
    show -(powerIndex α γ + 1/2) = -k-1/2 by unfold k; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (power_charge ξ hb s k isOpen_Ioo.add_left.measurableSet (power_enlargement hb hst.le R)) hD.le

#check power_cell_event
#print axioms power_cell_event
#check power_short_interval
#print axioms power_short_interval
end Unified.Theory03
