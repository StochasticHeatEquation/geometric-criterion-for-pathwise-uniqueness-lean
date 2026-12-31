import FinitePassage.Average

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open PathSpace.Group08 Group17.StableArray
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {a γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space} {u : ∀ n, Paths.Field (Ωn n)}
    {H : ℝ≥0 → Test → Ω → ℝ} {μ : FiniteMeasure ℝ}

def FiniteTests (Pn : ∀ n, Measure (Ωn n)) (μ : FiniteMeasure ℝ) (k : ℕ → ℕ)
    (N : ∀ n, Ωn n → Measure Point) (ν : ℕ → Measure Point) (b : Scheme a)
    (γ : ℝ) (u : ∀ n, Paths.Field (Ωn n)) : Prop :=
  (∀ n, StageMild (Pn n) μ (k n) (N n) (ν n) b γ (u n)) ∨
  (∀ n, StageEq (Pn n) μ (k n) (N n) (ν n) b γ (u n))

theorem average_on_Q {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {Yn : ∀ n, Ωn n → Y} {A : Ω → Y} {J : ∀ n, Test → Ωn n → ℝ}
    {N : ∀ n, Ωn n → Measure Point} {ν : ℕ → Measure Point} {b : Scheme a}
    {e : Y → ArrayR} (he : Continuous e)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop) (h : Admissible a γ)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hb : ∀ n, (∀ᵐ ω ∂Pn n, Boxes (k n) (N n ω)) ∧ Boxes (k n) (ν n))
    (eq : FiniteTests Pn μ k N ν b γ u)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (hi : Realized P F a (amplitude b γ v) H)
    (agree : ∀ n, ∀ g, Good g →
       J n g =ᵐ[Pn n] finiteNoise (N n) (ν n) (marked b γ (k n) (u n)) g)
    (law : ∀ T : ℕ, 0 < T → ∀ g : QT T → ℝ, Measurable g → Bornology.IsBounded (range g) →
      TendstoInDistribution (fun n ω => ((X n ω,Yn n ω),J n (zeroTest g) ω))
        atTop (fun ω => ((Z ω,A ω),H T (zeroTest g) ω)) Pn P) : Identity P μ v H := by
  have ha := approx_of_window (Yn:=Yn) (A:=A) (H:=H) he agree law
  rcases eq with hm | hw
  · exact average_of_mild hp hk h hu hx hb hm hv hz hi ha
  exact average_of_weak hk h hu hx hb hw hv hz hi ha

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.FiniteTests
#print axioms SHEClosed.Actual.Passage.FiniteTests
#check @SHEClosed.Actual.Passage.average_on_Q
#print axioms SHEClosed.Actual.Passage.average_on_Q
