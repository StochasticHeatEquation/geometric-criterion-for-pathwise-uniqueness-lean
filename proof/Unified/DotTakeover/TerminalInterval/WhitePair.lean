import Unified.Laplace30.G04WhiteA5R2
import Unified.DotTakeover.TerminalInterval.MassOnly

/-! The physical Gaussian comparison of G04 A4, re-exported by A5,
instantiated at the exact L34 continuous-pair contract. -/
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace Unified.TerminalInterval.WhiteTrace
open Laplace30.DualOrder (ContinuousPairs white_continuous_original_R2)
universe v
variable {γ : ℝ}

theorem pairs_at_two {α : ℝ} (e : α = 2) (hg : 1/α ≤ γ) (hg' : γ < 1) :
    ContinuousPairs.{v} α γ := by
  intro Ω m P p F c r d
  cases d with
  | white W =>
    intro b μ ν X Y u v hx hy t ht
    exact white_continuous_original_R2 (W:=W) (b:=b)
      ⟨by norm_num, le_rfl, hg, hg'⟩ ht hx hy
  | @marked δ N => exact False.elim (δ.property.2.ne e)

theorem white_pairs (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ContinuousPairs.{v} 2 γ :=
  pairs_at_two rfl hg hg'

end Unified.TerminalInterval.WhiteTrace
