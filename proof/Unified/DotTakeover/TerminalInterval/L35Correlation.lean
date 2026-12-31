import Unified.DotTakeover.TerminalInterval.Order
import Unified.Laplace30.OrderPair

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v
theorem corr_from_continuous {α γ : ℝ}
    (a : RootAux.Admissible α γ) (h : Laplace30.DualOrder.ContinuousPairs.{v} α γ) :
    LaplaceOrderCorr.{v} α γ := by
  intro Ω m P p F c r d b μ ν X Y u v hx hy _
  exact Laplace30.DualOrder.laplace_order_corr a h hx hy

#print axioms corr_from_continuous
end Unified.TerminalInterval
