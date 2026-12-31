import TQZBump

/-! The original R9Pairing coefficient declarations, in h,t,x order. -/
noncomputable section
namespace Unified.QuantZoom

abbrev Axes := ℝ × ℝ × ℝ

def testA (τ : ℝ) (φ : ℝ → ℝ) (p : Axes) :=
  φ p.1 * χ p.2 + p.1 * (deriv φ p.1 * χ p.2) + τ * (φ p.1 * χ p.2)
def testB (φ : ℝ → ℝ) (p : Axes) := -p.1 * (φ p.1 * χs p.2)
def testF (φ : ℝ → ℝ) (p : Axes) := -p.1/2 * (φ p.1 * χxx p.2)

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.testA
#print axioms Unified.QuantZoom.testB
#print axioms Unified.QuantZoom.testF
