import Unified.Gain37.Fee

noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Gain37
open ManyLog Local16 Local17.Physical
universe u
variable {α γ : ℝ} {w : Windows} {d : Data α γ}
    {e : Errors.{u} α γ w} {p : ℕ → Pair.{u} α γ}
set_option maxHeartbeats 1800000

abbrev Family := ℝ≥0 → Laplace30.Terminal
def OnDriver (p : Pair.{u} α γ) (K : Family) :=
  Hit27.Realized p.input p.coef γ K

theorem ball_eq (y r : ℝ) : Metric.ball y r = Ioo (y-r) (y+r) := by
  ext x
  rw [Metric.mem_ball,Real.dist_eq,abs_lt,mem_Ioo]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

end Unified.Gain37
