import Unified.DotTakeover.GroupSegmentPrefix

/- The exponents and the cost are chosen before the space, driver, starts,
   regularization choices, solution versions, mesh and segment. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM)
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Joint (scaling)
universe z

theorem starts {μ ν : FM} {d : ℝ} (hd : 0 < d) (π : ProbabilityMeasure ℝ)
    (h : (μ : Measure ℝ) = (ν : Measure ℝ) + ENNReal.ofReal d • (π : Measure ℝ)) :
    (μ.mass:ℝ) - (ν.mass:ℝ) = d := by
  have e := congrArg (fun M : Measure ℝ => M univ) h
  change (μ : Measure ℝ) univ = ((ν : Measure ℝ) + ENNReal.ofReal d • (π : Measure ℝ)) univ at e
  rw [add_apply,smul_apply,smul_eq_mul,show (π : Measure ℝ) univ = 1 from measure_univ,mul_one,
    ← FiniteMeasure.ennreal_mass,← FiniteMeasure.ennreal_mass] at e
  have e' := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.coe_toReal,ENNReal.coe_toReal,ENNReal.toReal_ofReal hd.le] at e'
  linarith

abbrev TestFamily := ∀ (Ω : Type z) [m : MeasurableSpace Ω],
  Measure Ω → Filtration ℝ≥0 m → Paths.Process Ω → (ℝ≥0 → Ω → ℝ) → Prop

def OnPairs (a γ : ℝ) (goal : TestFamily.{z}) : Prop :=
  ∀ (Ω : Type z) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
    (Z : Driver P F a) (ν : FM) (d : ℝ), 0 < d →
    ∀ (π : ProbabilityMeasure ℝ) (μ : FM),
    (μ : Measure ℝ) = (ν : Measure ℝ) + ENNReal.ofReal d • (π : Measure ℝ) →
    ∀ (ξ : ℝ) (hξ : 0 < ξ) (S : Set ℝ) (hS : OrdConnected S)
      (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
      (X Y : Paths.Process Ω) (u y : Paths.Field Ω),
    SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u →
    SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y →
    (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
    goal Ω (biased P X Y d) F Y (accrued Z (relative S ξ γ X Y u y))

def UniformShift (a γ : ℝ) : Prop :=
  ∃ c p K C : ℝ, 0 < c ∧ 0 < p ∧ 0 < K ∧ 0 ≤ C ∧
    OnPairs.{z} a γ (@fun _ _ Q F Y A => Shift Q F Y A (scaling a γ) c p K C)

def UniformSegments (a γ : ℝ) : Prop :=
  ∃ c p K C : ℝ, 0 < c ∧ 0 < p ∧ 0 < K ∧ 0 ≤ C ∧
    OnPairs.{z} a γ (@fun _ _ Q F Y A =>
      IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, AllSteps Y A (scaling a γ) c K w) ∧
      ∀ J l : ℕ, 1 ≤ l → l ≤ J → Result Q F Y A (scaling a γ) c p K C J l)

/-- Conditional reduction of simultaneous-segment-tail-proof to its
    original single-window dependency biased-shift-proof. -/
theorem uniform {a γ : ℝ} (h : UniformShift.{z} a γ) : UniformSegments.{z} a γ := by
  obtain ⟨c,p,K,C,hc,hp,hK,hC,hs⟩ := h
  refine ⟨c,p,K,C,hc,hp,hK,hC,?_⟩
  intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  have he := starts hd π hμ
  have ht := hs Ω P F Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  exact ⟨normalized hx hy ho hd he,prefix_steps hξ hS hb hf hx hy ho hd he c K,
    simultaneous_segment_tail hξ hS hb hf hx hy ho hd he hc hp hK hC ht⟩

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.starts
#print axioms Unified.DotTakeover.Segment.uniform
