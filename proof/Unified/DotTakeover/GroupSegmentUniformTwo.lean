import Unified.DotTakeover.GroupSegmentThroughTwo

/- All constants, including the fourth-moment bound and the power used
   in the dyadic log product, are fixed before any ordered pair. -/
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

theorem uniform_through_two {a γ C : ℝ}
    (h : BiasedShift.Range a γ) (hC : 0 ≤ C)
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
          (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
          BiasedShift.CompensatedTail Z (biased P X Y d)
            (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C) :
    UniformSegments.{z} a γ ∧
    (let c := BiasedShift.c a γ
     let p := BiasedShift.cPrime a γ
     let K := BiasedShift.K a γ
     let cost := BiasedShift.resultC a γ C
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
  have hp := BiasedShift.cPrime_pos h
  have hK := BiasedShift.K_pos h
  have hc := BiasedShift.c_pos h
  have hcst := BiasedShift.resultC_nonneg (α:=a) (γ:=γ) hC
  obtain ⟨he,he',hke,he₀,hep⟩ := prefixExponent_spec hp hK
  constructor
  · apply uniform_of_compensated h.a1 h.a2 h.g1 h.g2 hC
    intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
    exact hTail Ω P F Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy
      (ho.mono fun _ hw t _ => hw t)
  refine ⟨hc,hp,hK,hcst,he,he',hke,he₀,hep,price_one_le hp hcst hep,?_⟩
  intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  have ht := hTail Ω P F Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  obtain ⟨hQ,hsteps,results⟩ :=
    ordered_growth_inputs h hξ hS hb hf hx hy ho hd (starts hd π hμ) hC ht
  let : IsProbabilityMeasure (biased P X Y d) := hQ
  refine ⟨hQ,hsteps,?_⟩
  intro J l hl hj
  have r := results J l hl hj
  exact ⟨r,r.measurable,(r.moment _ he₀ hep).1,fun _ hG => r.moment_event he₀ hep hG⟩

end Unified.DotTakeover.Segment
