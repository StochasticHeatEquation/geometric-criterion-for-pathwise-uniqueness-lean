import Unified.DotTakeover.GroupSegmentWeighted

/- Interface for the weighted deterministic-window estimate. It involves
   no dyadic union and no moment or right-endpoint estimate. The operator
   charge uses (r, r+sδ] under the original time coordinate. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

open Unified.Local16 Unified.Couple Unified.Stable
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ d : ℝ} {S : Set ℝ}
    {X : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
    {R : Ω → ℝ≥0 → ℝ → ℝ}


variable {Q : Measure Ω} {Z : Driver P F a}

def weightedEvent (Y : Paths.Process Ω) (R : Ω → ℝ≥0 → ℝ → ℝ)
    (a k c K : ℝ) (r : ℝ≥0) (s δ D x : ℝ) : Set Ω :=
  {w | x*δ^c*(1+(charge a R r (along r s δ) w).toReal)^K <
    swing (fun q => weightedRead Y k r s D q w) 0 δ /
      (1+weightedRead Y k r s D 0 w)}

def WeightedEvents (Q : Measure Ω) (F : Filtration ℝ≥0 m) (Y : Paths.Process Ω)
    (R : Ω → ℝ≥0 → ℝ → ℝ) (a k c p K C : ℝ) : Prop :=
  ∀ (r : ℝ≥0) (s δ D : ℝ), 0 < s → δ ∈ Ioc (0:ℝ) 1 → (r:ℝ)+s*δ ≤ 2 →
    D ∈ Icc (31+δ) 34 → ∀ x : ℝ, 1 ≤ x → ∀ G, MeasurableSet[F r] G →
    Q.real (weightedEvent Y R a k c K r s δ D x ∩ G) ≤ C*x^(-p)*δ^p*Q.real G

def WeightedConditional (Q : Measure Ω) (F : Filtration ℝ≥0 m) (Y : Paths.Process Ω)
    (R : Ω → ℝ≥0 → ℝ → ℝ) (a k c p K C : ℝ) : Prop :=
  ∀ (r : ℝ≥0) (s δ D : ℝ), 0 < s → δ ∈ Ioc (0:ℝ) 1 → (r:ℝ)+s*δ ≤ 2 →
    D ∈ Icc (31+δ) 34 → ∀ x : ℝ, 1 ≤ x →
      let E := weightedEvent Y R a k c K r s δ D x
      MeasurableSet E ∧ Q[E.indicator (fun _ => (1:ℝ)) | F r] ≤ᵐ[Q] (fun _ => C*x^(-p)*δ^p)

theorem WeightedConditional.events [IsProbabilityMeasure Q]
    (h : WeightedConditional Q F Y R a k c p K C) :
    WeightedEvents Q F Y R a k c p K C := by
  intro r s δ D hs hd he hD x hx G hG
  obtain ⟨hm,ht⟩ := h r s δ D hs hd he hD x hx
  exact event_of_conditional (F.le _) hm hG ht

theorem WeightedEvents.shift (Z : Driver P F a)
    (h : WeightedEvents Q F Y R a k c p K C)
    (hfin : ∀ᵐ w ∂Q, charge a R 0 2 w < ∞) :
    Shift Q F Y (accrued Z R) k c p K C := by
  intro r s δ D hs hd he hD x hx G hG
  refine le_trans (le_of_eq ?_) (h r s δ D hs hd he hD x hx G hG)
  unfold Measure.real
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hfin] with w hw
  simp only [mem_inter_iff,weightedEvent,mem_ofPred_eq,weighted_eq hs,
    accrued_interval Z hs hd.1 he hw]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem segment_of_weighted
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (hc : 0 < c) (hp : 0 < p) (hK : 0 < K) (hC : 0 ≤ C)
    (hs : WeightedConditional (biased P X Y d) F Y (relative S ξ γ X Y u y)
      a (scaling a γ) c p K C) :
    ∀ J l : ℕ, 1 ≤ l → l ≤ J → Result (biased P X Y d) F Y
      (accrued Z (relative S ξ γ X Y u y)) (scaling a γ) c p K C J l := by
  let : IsProbabilityMeasure (biased P X Y d) := normalized hx hy ho hd he
  have hfin := (bias_clock hξ hS hb hf hx hy ho hd he).mono fun _ hw => hw.1
  exact simultaneous_segment_tail hξ hS hb hf hx hy ho hd he hc hp hK hC
    (hs.events.shift Z hfin)

universe z
def UniformWeighted (a γ : ℝ) : Prop :=
  ∃ c p K C : ℝ, 0 < c ∧ 0 < p ∧ 0 < K ∧ 0 ≤ C ∧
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
          WeightedConditional (biased P X Y d) F Y (relative S ξ γ X Y u y)
            a (scaling a γ) c p K C

theorem uniform_of_weighted (h : UniformWeighted.{z} a γ) : UniformSegments.{z} a γ := by
  apply uniform
  obtain ⟨c,p,K,C,hc,hp,hK,hC,hs⟩ := h
  refine ⟨c,p,K,C,hc,hp,hK,hC,?_⟩
  intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  have he := starts hd π hμ
  let : IsProbabilityMeasure (biased P X Y d) := normalized hx hy ho hd he
  have ht := hs Ω P F Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  exact ht.events.shift Z ((bias_clock hξ hS hb hf hx hy ho hd he).mono fun _ hw => hw.1)

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.WeightedEvents.shift
#print axioms Unified.DotTakeover.Segment.segment_of_weighted
#print axioms Unified.DotTakeover.Segment.uniform_of_weighted
