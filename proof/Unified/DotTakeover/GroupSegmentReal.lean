import Unified.DotTakeover.GroupSegmentUniformTwo
import Unified.DotTakeover.GroupSegmentTail28

/- Simultaneous segment tail with explicit constants before any
   noise, regularization, pair of paths, initial states or indices. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
open Unified.Local17.Physical (FM)
universe z

theorem simultaneous_segment_tail_through_two {a γ : ℝ}
    (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1) :
    UniformSegments.{z} a γ ∧
    (let c := BiasedShift.c a γ
     let p := BiasedShift.cPrime a γ
     let K := BiasedShift.K a γ
     let cost := BiasedShift.resultC a γ (DotBias6.tailFactor a)
     let e := prefixExponent p K
     let M := price (unitCost cost p) p (4*e)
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
               (∫ w in G, (f w ^ e)^4 ∂Q) ≤ Q.real G * M) := by
  have h : BiasedShift.Range a γ := ⟨ha,ha',hg,hg'⟩
  apply uniform_through_two.{z} h (DotBias6.tailFactor_nonneg a)
  intro Ω m P iP F fc fr Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  exact real_tail_through_two h hξ hS hb hf hx hy ho hd (starts hd π hμ)

/-- The original all-time-order statement, with only the four scalar
    parameter inequalities. The preceding theorem also covers the local case. -/
theorem uniform_segments_real {a γ : ℝ}
    (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1) :
    UniformSegments.{z} a γ :=
  (simultaneous_segment_tail_through_two.{z} ha ha' hg hg').1

end Unified.DotTakeover.Segment
