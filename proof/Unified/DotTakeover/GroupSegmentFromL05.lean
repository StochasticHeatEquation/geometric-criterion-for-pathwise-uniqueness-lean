import Unified.DotTakeover.GroupSegmentClient

/- The one remaining analytic premise is the original compensated tail
   under the same driver and the same size-biased law. All constants
   precede the sample space, starts, active interval and mesh. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
open Unified.Local17.Physical (FM)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ d C D x : ℝ} {S : Set ℝ}
    {X Y : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
    {R : Ω → ℝ≥0 → ℝ → ℝ} {r b h : ℝ≥0}

universe z

theorem uniform_of_compensated (ha : 1 < a) (ha' : a ≤ 2)
    (hg : 1/a ≤ γ) (hg' : γ < 1) (hC : 0 ≤ C)
    (hTail :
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
          BiasedShift.CompensatedTail Z (biased P X Y d)
            (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C) :
    UniformSegments.{z} a γ := by
  have hr : BiasedShift.Range a γ := ⟨ha,ha',hg,hg'⟩
  apply uniform_of_single_segment
  refine ⟨BiasedShift.c a γ,BiasedShift.cPrime a γ,BiasedShift.K a γ,
    BiasedShift.resultC a γ C,BiasedShift.c_pos hr,BiasedShift.cPrime_pos hr,
    BiasedShift.K_pos hr,BiasedShift.resultC_nonneg hC,?_⟩
  intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  exact bare_of_compensated hr hξ hS hb hf hx hy ho hd (starts hd π hμ) hC
    (hTail Ω P F Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho)

variable [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F a}

theorem fourth_of_compensated (hrange : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (hC : 0 ≤ C)
    (hTail : BiasedShift.CompensatedTail Z (biased P X Y d)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C)
    {J l : ℕ} (hl : 1 ≤ l) (hj : l ≤ J)
    {e : ℝ} (he₀ : 0 < 4*e) (hep : 4*e < BiasedShift.cPrime a γ) :
    let Q := biased P X Y d
    let A := accrued Z (relative S ξ γ X Y u y)
    let f := factor Y A (scaling a γ) (BiasedShift.c a γ) (BiasedShift.K a γ) J l
    let p := BiasedShift.cPrime a γ
    let M := price (unitCost (BiasedShift.resultC a γ C) p) p (4*e)
    Measurable[F (v J (l-1))] f ∧ Integrable (fourth f e) Q ∧
    ∀ G, MeasurableSet[F (v J l)] G → (∫ w in G, (f w ^ e)^4 ∂Q) ≤ Q.real G * M := by
  let : IsProbabilityMeasure (biased P X Y d) := normalized hx hy ho hd he
  have r := segments_of_compensated hrange hξ hS hb hf hx hy ho hd he hC hTail J l hl hj
  exact ⟨r.measurable,(r.moment e he₀ hep).1,fun _ hG => r.moment_event he₀ hep hG⟩

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.uniform_of_compensated
#print axioms Unified.DotTakeover.Segment.fourth_of_compensated
