import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! These are the original declarations moved out of Spatial. -/
noncomputable section
open scoped ContDiff
namespace Unified.QuantZoom

def bump (t : ℝ) := Real.smoothTransition (2 - 2*t^2)
def χ (p : ℝ × ℝ) := bump (p.1-2) * bump p.2
def χs (p : ℝ × ℝ) := deriv bump (p.1-2) * bump p.2
def χxx (p : ℝ × ℝ) := bump (p.1-2) * deriv (deriv bump) p.2

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

theorem chi_smooth : ContDiff ℝ ∞ χ :=
  (bump_smooth.comp (contDiff_fst.sub contDiff_const)).mul (bump_smooth.comp contDiff_snd)

theorem chi_nonneg (p : ℝ × ℝ) : 0 ≤ χ p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.bump_smooth
#print axioms Unified.QuantZoom.chi_smooth
#print axioms Unified.QuantZoom.chi_nonneg
