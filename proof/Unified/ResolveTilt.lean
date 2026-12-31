import Unified.ResolveProbe

/-! Backward time heat tests and their ordinary (uncompensated) Laplace exponents. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

def Probe.flow (f : Probe) (r : ℝ) := f.smooth (Real.sqrt r)
theorem Probe.flow_apply (f : Probe) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (f.flow r).f x = Mild.heat f.f r x := by
  change Mild.heat f.f ((Real.sqrt r)^2) x = _
  rw [Real.sq_sqrt hr]

variable {Ω : Type*}
def price (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ) (s : ℝ≥0) (ω : Ω) :=
  ∫ x, ((f.flow (r-s)).f x)^a * (u s ω x : ℝ)^j

def charge (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ s in Ioc (0:ℝ) (t:ℝ), price u a j f r s.toNNReal ω

def tilt (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  (f.flow (r-t)).test (X t ω) * exp (-charge u a j f r t ω)

def TiltEquation [m : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ) : Prop :=
  ∀ (f : Probe) (r : ℝ) (s t : ℝ≥0), s ≤ t → (t:ℝ) < r →
    ∀ A : Set Ω, MeasurableSet[F s] A →
    (∫ ω in A, tilt X u a j f r t ω ∂P) = ∫ ω in A, tilt X u a j f r s ω ∂P

end Unified.Resolve
