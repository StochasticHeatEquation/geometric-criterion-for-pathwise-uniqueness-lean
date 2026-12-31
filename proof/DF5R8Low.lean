import DF5Decay
import Unified.Local18.ActualPositiveBands
import Unified.Local18.WeakHeightLowWindow
import Unified.Local17.WeakRealization

/-! One constant for all physical windows and all pairs. Take actual
positive-band estimates at the origin before introducing either path. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5
open Unified.Local17.Physical Unified.Local18
universe w
variable {γ b : ℝ}

theorem white_window_low (hg : 1/2 ≤ γ ∧ γ < 1) (hb : 0 < b) :
    WindowLow.{w} .white γ b := by
  have actual := white_actual_law.{w} hg
  obtain ⟨B,hB,bands⟩ := actual_pointwise_bands actual
  obtain ⟨p,q⟩ := actual_band_exponents actual
  have hH : 0 ≤ b^(-1/(1-γ)) := Real.rpow_nonneg hb.le _
  obtain ⟨A,hA,bd⟩ := actual_height_window actual (by norm_num) p q hB hH
    (fun ν hn => (bands ν hn 0).2)
  refine ⟨A,hA,?_⟩
  intro S mS Q iQ G rg cg μ ν X Y u v pair h hh _ l hl x
  obtain ⟨W,hx,hy⟩ := pair
  exact ⟨bd hx.paths (Shift.white_transition hx) h l x hh hl,
    bd hy.paths (Shift.white_transition hy) h l x hh hl⟩

theorem jump_window_low (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1) (hb : 0 < b) :
    WindowLow.{w} (.jump a) γ b := by
  have actual := jump_actual_law.{w} (a:=a) hg
  obtain ⟨B,hB,bands⟩ := actual_pointwise_bands actual
  obtain ⟨p,q⟩ := actual_band_exponents actual
  have hH : 0 ≤ b^(-1/(1-γ)) := Real.rpow_nonneg hb.le _
  obtain ⟨A,hA,bd⟩ := actual_height_window actual a.property.1 p q hB hH
    (fun ν hn => (bands ν hn 0).2)
  refine ⟨A,hA,?_⟩
  intro S mS Q iQ G rg cg μ ν X Y u v pair h hh _ l hl x
  obtain ⟨D,hx,hy⟩ := pair
  exact ⟨bd hx.paths (Shift.jump_transition hx) h l x hh hl,
    bd hy.paths (Shift.jump_transition hy) h l x hh hl⟩

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_window_low
#print axioms CriticalGeometry.DF5.white_window_low
#check @CriticalGeometry.DF5.jump_window_low
#print axioms CriticalGeometry.DF5.jump_window_low
