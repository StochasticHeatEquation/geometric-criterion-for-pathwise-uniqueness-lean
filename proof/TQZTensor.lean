import TQZBump
import Factors12

/-! The five unchanged tensor tests from AdjointTransfer12. -/
noncomputable section
namespace Unified.QuantZoom
open Gen.Par.Physical (Test)

def tensor12 (φ : ℝ → ℝ) : Test := fun t x h => φ h * χ (t,x)
def tensorH12 (φ : ℝ → ℝ) : Test := fun t x h => deriv φ h * χ (t,x)
def tensorT12 (φ : ℝ → ℝ) : Test := fun t x h => φ h * χs (t,x)
def tensorX12 (φ : ℝ → ℝ) : Test := fun t x h => φ h * (bump (t-2) * deriv bump x)
def tensorXX12 (φ : ℝ → ℝ) : Test := fun t x h => φ h * χxx (t,x)

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.tensor12
#print axioms Unified.QuantZoom.tensorH12
#print axioms Unified.QuantZoom.tensorT12
#print axioms Unified.QuantZoom.tensorX12
#print axioms Unified.QuantZoom.tensorXX12
