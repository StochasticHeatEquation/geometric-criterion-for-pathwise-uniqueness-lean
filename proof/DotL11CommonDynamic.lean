import DotL11CommonRight

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- Deterministic operator readings along a *single* process I with right limits
equal to its values. There is no random-time equality among the inputs. -/
structure Reading (P : Measure Ω) (G : Mild.Test → Ω → ℝ) (T : ℝ≥0)
    (φ : Mild.Family) (I : ℝ≥0 → Ω → ℝ) : Prop where
  right : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun z => I z ω) (Ioi t) t
  fixed : ∀ t ≤ T, G (Mild.onTime t φ) =ᵐ[P] I t

theorem dynamic_all (sol : SchemePath D r.scheme γ μ X a) (op : Mild.Operator P X T G)
    (h : Mild.Regular T φ ψ C) (hI : Reading P G T φ I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, pair (X t ω) (φ t) = pair μ (φ 0) +
      (∫ v in Ioc (0:ℝ) t, Mild.rate (fun z => X z ω) φ ψ v) + I t ω := by
  have data := scheme_data sol
  refine all_times (Y:=fun t ω => pair (X t ω) (φ t))
    (Z:=fun t ω => pair μ (φ 0) +
        (∫ v in Ioc (0:ℝ) t, Mild.rate (fun z => X z ω) φ ψ v) + I t ω) ?_ ?_ ?_
  · filter_upwards [data.cadlag] with ω hw t ht
    exact test_right h hw ht
  · filter_upwards [op.dynamic h data.cadlag,hI.right] with ω hω hi t ht
    exact (continuousWithinAt_const.add (rate_right hω.1 ht)).add (hi t ht)
  intro t ht
  filter_upwards [(op.restrict ht).dynamic (regular_restrict h ht) data.cadlag,
      data.initial,hI.fixed t ht] with ω hw he hi
  exact hw.2.trans (by rw [he,hi])

theorem dynamic_at (sol : SchemePath D r.scheme γ μ X a) (op : Mild.Operator P X T G)
    (h : Mild.Regular T φ ψ C) (hI : Reading P G T φ I)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T) :
    ∀ᵐ ω ∂P, pair (X (τ ω) ω) (φ (τ ω)) = pair μ (φ 0) +
      (∫ v in Ioc (0:ℝ) (τ ω : ℝ), Mild.rate (fun z => X z ω) φ ψ v) + I (τ ω) ω :=
  (dynamic_all sol op h hI).mono (fun ω hω => hω _ (hτ ω))

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
