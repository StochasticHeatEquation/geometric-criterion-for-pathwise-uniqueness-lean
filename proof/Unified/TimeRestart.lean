import Unified.TimeApprox
import Unified.TimeCost
import Unified.TimeUCP
import Unified.TimeDrift

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable Unified.Clock Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {τ : Ω → ℝ≥0}
    {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

/-- Change of time, with the shifted PRM obligation explicit. -/
theorem compensated_shift (hi : Compensated D g I)
    {E : MarkedPRM a P (filtration hτ)}
    (hn : ∀ ω, E.N ω = shiftedMeasure D (τ ω) ω) :
    Compensated E (shifted τ g) (fun t ω => I (τ ω+t) ω - I (τ ω) ω) := by
  have hp : MarkedPredictable (filtration hτ) (shifted τ g) := markedField hτ hi.predictable
  have hc := cost_shift hi.localCost τ
  have hu := trunc_rect hi.predictable a
  have ht : Measurable τ := (initial_measurable hτ).mono ((filtration hτ).le _) le_rfl
  refine (compensated_iff hp).mpr ⟨hc, (E.approx_iff hc hp (approx_shift hτ hi.predictable a) _).mp ?_⟩
  exact translated_ucp ht ((D.approx_iff hi.localCost hi.predictable hu I).mpr hi.isIntegral)
    (fun n => value_shift hn (hu.finite n))

theorem compensated_countable (hc : (range τ).Countable) (hi : Compensated D g I) :
    Compensated (stoppedPRM D hτ hc) (shifted τ g)
      (fun t ω => I (τ ω+t) ω - I (τ ω) ω) :=
  compensated_shift hτ hi fun _ => rfl

variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem shifted_equation (h : LocalSolution D γ μ X u)
    {E : MarkedPRM a P (filtration hτ)}
    (hn : ∀ ω, E.N ω = shiftedMeasure D (τ ω) ω) (f : ℝ → ℝ) (hf : IsTest f) :
    ∃ J, Compensated E (fun z => markField γ (fun s ω => u (τ ω+s) ω) f z.1 z.2) J ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (drift (fun s z => X (τ z+s) z) f ω) (Ioc (0:ℝ) t) volume ∧
      pair (X (τ ω+t) ω) f = pair (X (τ ω) ω) f +
        (1/2 : ℝ) * (∫ s in Ioc (0:ℝ) t, drift (fun v z => X (τ z+v) z) f ω s) +
        J t ω := by
  obtain ⟨I,hi,he⟩ := h.increments f hf
  refine ⟨_,compensated_shift hτ hi hn,?_⟩
  filter_upwards [he] with ω hw t
  obtain ⟨ht,ht'⟩ := hw (τ ω) (τ ω+t) le_self_add
  obtain ⟨hj,hj'⟩ := drift_shift τ X f ω t ht
  exact ⟨hj,by rw [hj']; exact ht'⟩

theorem countable_equation (hc : (range τ).Countable) (h : LocalSolution D γ μ X u)
    (f : ℝ → ℝ) (hf : IsTest f) :
    ∃ J, Compensated (stoppedPRM D hτ hc) (fun z => markField γ (fun s ω => u (τ ω+s) ω) f z.1 z.2) J ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (drift (fun s z => X (τ z+s) z) f ω) (Ioc (0:ℝ) t) volume ∧
      pair (X (τ ω+t) ω) f = pair (X (τ ω) ω) f +
        (1/2 : ℝ) * (∫ s in Ioc (0:ℝ) t, drift (fun v z => X (τ z+v) z) f ω s) +
        J t ω :=
  shifted_equation hτ h (fun _ => rfl) f hf
end Unified.Shift
