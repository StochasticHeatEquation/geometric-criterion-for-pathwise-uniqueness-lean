import Unified.DotTakeover.GroupSegmentWindow

/- Conditional-probability-only interface. A bounded measurable version
   of the real indicator is derived from the actual path and clock.
   No extra regularity or integrability input is requested. -/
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

def BareConditional (Q : Measure Ω) (F : Filtration ℝ≥0 m) (Y : Paths.Process Ω)
    (R : Ω → ℝ≥0 → ℝ → ℝ) (a k c p K C : ℝ) : Prop :=
  ∀ (r : ℝ≥0) (s δ D : ℝ), 0 < s → δ ∈ Ioc (0:ℝ) 1 → (r:ℝ)+s*δ ≤ 2 →
    D ∈ Icc (31+δ) 34 → ∀ x : ℝ, 1 ≤ x →
      let E := weightedEvent Y R a k c K r s δ D x
      Q[E.indicator (fun _ => (1:ℝ)) | F r] ≤ᵐ[Q] (fun _ => C*x^(-p)*δ^p)


theorem indicator_eq (Z : Driver P F a)
    (hfin : ∀ᵐ w ∂Q, charge a R 0 2 w < ∞)
    {r : ℝ≥0} (hs : 0 < s) (hd : 0 < δ) (he : (r:ℝ)+s*δ ≤ 2) :
    (zoomEvent Y (accrued Z R) k c K r s δ D x).indicator (fun _ => (1:ℝ)) =ᵐ[Q]
      (weightedEvent Y R a k c K r s δ D x).indicator (fun _ => (1:ℝ)) := by
  filter_upwards [hfin] with w hw
  have e : w ∈ zoomEvent Y (accrued Z R) k c K r s δ D x ↔
      w ∈ weightedEvent Y R a k c K r s δ D x := by
    simp only [zoomEvent,weightedEvent,mem_ofPred_eq,weighted_eq hs,accrued_interval Z hs hd he hw]
  by_cases h : w ∈ zoomEvent Y (accrued Z R) k c K r s δ D x
  · rw [indicator_of_mem h,indicator_of_mem (e.mp h)]
  rw [indicator_of_notMem h,indicator_of_notMem (mt e.mpr h)]

theorem BareConditional.shift [F.IsComplete P] [IsProbabilityMeasure Q]
    (Z : Driver P F a) (ha : Adapted F Y) (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w))
    (had : Adapted F (accrued Z R)) (hfin : ∀ᵐ w ∂Q, charge a R 0 2 w < ∞)
    (h : BareConditional Q F Y R a k c p K C) :
    Shift Q F Y (accrued Z R) k c p K C := by
  apply shift_of_conditional
  intro r s δ D hs hd he hD x hx
  have hD' : δ < D := by linarith [hD.1]
  have hm := zoomEvent_meas (r:=r) (k:=k) (c:=c) (K:=K) ha hc had hs hd.1 hD' x
  refine ⟨F.le _ _ hm,?_⟩
  have eq := indicator_eq (Y:=Y) (k:=k) (c:=c) (K:=K) (D:=D) (x:=x) Z hfin hs hd.1 he
  filter_upwards [condExp_congr_ae (m:=F r) eq,h r s δ D hs hd he hD x hx] with w hw ht
  exact hw.trans_le ht

variable [F.IsComplete P] [F.IsRightContinuous]

theorem shift_of_single_segment
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (hs : BareConditional (biased P X Y d) F Y (relative S ξ γ X Y u y)
      a (scaling a γ) c p K C) :
    Shift (biased P X Y d) F Y (accrued Z (relative S ξ γ X Y u y))
      (scaling a γ) c p K C := by
  let : IsProbabilityMeasure (biased P X Y d) := normalized hx hy ho hd he
  have ux := path_data hx
  have uy := path_data hy
  have had : Adapted F (accrued Z (relative S ξ γ X Y u y)) :=
    accrued_adapted Z (relative_meas hS.measurableSet ux.adapted uy.adapted
      ux.predictable uy.predictable)
  exact hs.shift Z uy.adapted uy.cadlag had
    ((bias_clock hξ hS hb hf hx hy ho hd he).mono fun _ hw => hw.1)

theorem segment_of_single_segment
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (hc : 0 < c) (hp : 0 < p) (hK : 0 < K) (hC : 0 ≤ C)
    (hs : BareConditional (biased P X Y d) F Y (relative S ξ γ X Y u y)
      a (scaling a γ) c p K C) :
    ∀ J l : ℕ, 1 ≤ l → l ≤ J → Result (biased P X Y d) F Y
      (accrued Z (relative S ξ γ X Y u y)) (scaling a γ) c p K C J l :=
  simultaneous_segment_tail hξ hS hb hf hx hy ho hd he hc hp hK hC
    (shift_of_single_segment hξ hS hb hf hx hy ho hd he hs)

universe z
def UniformBare (a γ : ℝ) : Prop :=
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
          BareConditional (biased P X Y d) F Y (relative S ξ γ X Y u y)
            a (scaling a γ) c p K C

theorem uniform_of_single_segment (h : UniformBare.{z} a γ) : UniformSegments.{z} a γ := by
  apply uniform
  obtain ⟨c,p,K,C,hc,hp,hK,hC,hs⟩ := h
  refine ⟨c,p,K,C,hc,hp,hK,hC,?_⟩
  intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  exact shift_of_single_segment hξ hS hb hf hx hy ho hd (starts hd π hμ)
    (hs Ω P F Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho)

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.shift_of_single_segment
#print axioms Unified.DotTakeover.Segment.segment_of_single_segment
#print axioms Unified.DotTakeover.Segment.uniform_of_single_segment
