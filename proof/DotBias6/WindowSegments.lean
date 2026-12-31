import DotBias6.WindowTail
import Unified.DotTakeover.GroupSegmentUniformTwo
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace DotBias6
universe z u₁ u₂

variable {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ ξ d : ℝ} {S : Set ℝ} {X Y : Paths.Process Ω} {u y : Paths.Field Ω}
    {μ ν : FiniteMeasure ℝ} {Z : Driver P F α}
    {hξ : 0 < ξ} {hS : OrdConnected S} {hb : α < 2 → Bornology.IsBounded S}
    {hf : α = 2 → S = univ}

open Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM)
open SHEClosed.Joint (scaling)

theorem original_through_two {a γ : ℝ} (h : BiasedShift.Range a γ) :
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
          (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
          BiasedShift.CompensatedTail Z (biased P X Y d)
            (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) (DotBias6.tailFactor a) := by
  intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  exact window_compensated_tail h hx hy ho hd (starts hd π hμ)

theorem segments_through_two {a γ : ℝ} (h : BiasedShift.Range a γ) :
    UniformSegments.{z} a γ ∧
    (let c := BiasedShift.c a γ
     let p := BiasedShift.cPrime a γ
     let K := BiasedShift.K a γ
     let cost := BiasedShift.resultC a γ (DotBias6.tailFactor a)
     let e := prefixExponent p K
     let M := Unified.DotTakeover.Segment.price (Unified.DotTakeover.Segment.unitCost cost p) p (4*e)
     0 < c ∧ 0 < p ∧ 0 < K ∧ 0 ≤ cost ∧
     0 < e ∧ e < 1 ∧ 2*K*e ≤ 1 ∧ 0 < 4*e ∧ 4*e < p ∧ 1 ≤ M ∧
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
           (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
           let Q := biased P X Y d
           let A := accrued Z (relative S ξ γ X Y u y)
           IsProbabilityMeasure Q ∧
           (∀ᵐ w ∂Q, AllSteps Y A (scaling a γ) c K w) ∧
           ∀ J l : ℕ, 1 ≤ l → l ≤ J →
             let f := factor Y A (scaling a γ) c K J l
             Result Q F Y A (scaling a γ) c p K cost J l ∧
             Measurable[F (v J (l-1))] f ∧ Integrable (fourth f e) Q ∧
             ∀ G, MeasurableSet[F (v J l)] G →
               (∫ w in G, (f w ^ e)^4 ∂Q) ≤ Q.real G * M) :=
  uniform_through_two h (DotBias6.tailFactor_nonneg a) (original_through_two h)

theorem actual_uniform_segments {a γ : ℝ} (h : BiasedShift.Range a γ) :
    UniformSegments.{z} a γ :=
  (segments_through_two h).1

#print axioms original_through_two
#print axioms segments_through_two
#print axioms actual_uniform_segments
end DotBias6
