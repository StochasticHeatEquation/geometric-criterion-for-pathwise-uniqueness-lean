import Unified.ResolveDensity

/-! The discounted backward heat identity. The measure at time zero
may be singular. The derivative is only required from the right. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

def UniformMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : Paths.Field Ω)
    (q : ℝ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ᵐ x : ℝ ∂volume, (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C

def Generator (P initial terminal : Law) (a j l E : ℝ) : Prop :=
  ∀ f : Probe, ∀ w ∈ Ioo (0:ℝ) 1, ∀ k : Probe,
    (∀ x, k.f x = (f.smooth w).f x ^ a) →
    HasDerivWithinAt (fun u => (f.smooth u).result P)
      (2*w*(l*(f.smooth w).result P + E*(f.smooth w).result terminal -
        (f.smooth w).result initial - rate P (f.smooth w) k j)) (Ici w) w

end Unified.Resolve
