import Unified.DotTakeover.GroupSegmentCut
import Unified.DotTakeover.GroupSegmentGrowth

/- Prefix estimates for the [0,2] order quantifier in ordered-growth.
   Use the event theorem of L05 on each actual history set. -/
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
variable [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F a}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem steps_from_finite_clock {Q : Measure Ω} (Z : Driver P F a)
    {R : Ω → ℝ≥0 → ℝ → ℝ} (hcad : ∀ᵐ w ∂Q, IsCadlag (fun t => Y t w))
    (hfin : ∀ᵐ w ∂Q, charge a R 0 2 w < ∞) (k c K : ℝ) :
    ∀ᵐ w ∂Q, AllSteps Y (accrued Z R) k c K w := by
  filter_upwards [hcad,hfin] with w hc hf J l hl hj
  have ht : v J (l-1) ≤ 2 := NNReal.coe_le_coe.mp
    ((v_le (show l-1 ≤ J by omega)).trans (by norm_num))
  have hr : v J l ≤ v J (l-1) := v_anti (by omega)
  have hd : 0 ≤ Δ (accrued Z R) J l w := by
    rw [Δ,accrued_increment Z hr ht hf]
    exact ENNReal.toReal_nonneg
  exact ⟨hd,fun _ hi => endpoint_step hc hi hd⟩

theorem weighted_events_on_history {scheme : Scheme a} {Q : Measure Ω}
    {R : Ω → ℝ≥0 → ℝ → ℝ}
    (hrange : BiasedShift.Range a γ)
    (hy : SchemePath Z scheme γ ν Y y)
    (hac : Q ≪ P) (hR : Unified.Tail.Pred F (fun t w z => R w t z))
    (hfin : ∀ᵐ w ∂Q, charge a R 0 2 w < ∞)
    (hC : 0 ≤ C)
    (hTail : BiasedShift.CompensatedTail Z Q (fun t w z => R w t z) C)
    [IsProbabilityMeasure Q] :
    WeightedEvents Q F Y R a (scaling a γ)
      (BiasedShift.c a γ) (BiasedShift.cPrime a γ) (BiasedShift.K a γ) (BiasedShift.resultC a γ C) := by
  intro r s δ D hs hδ hT hD x hx1 G hG
  let b := s.toNNReal
  let t := δ.toNNReal
  have hb' : 0 < b := Real.toNNReal_pos.mpr hs
  have ht : 0 < t := Real.toNNReal_pos.mpr hδ.1
  have bs : (b:ℝ) = s := Real.coe_toNNReal _ hs.le
  have te : (t:ℝ) = δ := Real.coe_toNNReal _ hδ.1.le
  have ht' : t ≤ 1 := NNReal.coe_le_coe.mp (by rw [te,NNReal.coe_one]; exact hδ.2)
  have ht2 : Window05.time r b t ≤ 2 := by
    apply NNReal.coe_le_coe.mp
    simp only [Window05.time,NNReal.coe_add,NNReal.coe_mul,bs,te]
    norm_num
    exact hT
  have hlo : 31+(t:ℝ) ≤ D := by rw [te]; exact hD.1
  have hd' : (t:ℝ) < D := by linarith
  have hRf : ∀ᵐ w ∂Q,
      Unified.Tail.clock a r (Window05.time r b t) (fun t w z => R w t z) w ≠ ∞ := by
    filter_upwards [hfin] with w hw
    exact ne_top_of_le_ne_top hw.ne
      (lintegral_mono_set (Ioc_subset_Ioc r.val_nonneg (NNReal.coe_le_coe.mpr ht2)))
  have hu := BiasedShift.biased_shift_event_test_conditional hrange hb' ht ht' ht2 hlo hD.2
    hy hac hR hRf hC hTail hx1 hG
  have heq : Q (weightedEvent Y R a (scaling a γ) (BiasedShift.c a γ)
      (BiasedShift.K a γ) r s δ D x ∩ G) =
      Q (G ∩ BiasedShift.failure Y r b t a γ D x (fun t w z => R w t z)) := by
    apply measure_congr
    filter_upwards [(path_data hy).cadlag.filter_mono hac.ae_le] with w hw
    have eu := weighted_failure (r:=r) (a:=a) (γ:=γ) (x:=x) (R:=R) hb' hd' hw
    rw [bs,te] at eu
    exact ⟨fun h => ⟨h.2,eu.mp h.1⟩,fun h => ⟨eu.mpr h.2,h.1⟩⟩
  have h0 : 0 ≤ BiasedShift.resultC a γ C*(t:ℝ)^(BiasedShift.cPrime a γ)*
      x^(-BiasedShift.cPrime a γ) := by
    have := BiasedShift.resultC_nonneg (α:=a) (γ:=γ) hC
    have hx : 0 < x := zero_lt_one.trans_le hx1
    positivity
  have bound := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q G)) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal h0,te] at bound
  unfold Measure.real
  rw [heq]
  exact bound.trans_eq (by ring)

theorem ordered_growth_inputs (hrange : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (hC : 0 ≤ C)
    (hTail : BiasedShift.CompensatedTail Z (biased P X Y d)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C) :
    let c := BiasedShift.c a γ
    let p := BiasedShift.cPrime a γ
    let K := BiasedShift.K a γ
    let cost := BiasedShift.resultC a γ C
    let Q := biased P X Y d
    let A := accrued Z (relative S ξ γ X Y u y)
    IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, AllSteps Y A (scaling a γ) c K w) ∧
      ∀ J l : ℕ, 1 ≤ l → l ≤ J → Result Q F Y A (scaling a γ) c p K cost J l := by
  obtain ⟨hQ,hfin⟩ := clock_through_two hξ hS hb hf hx hy ho hd he
  let : IsProbabilityMeasure (biased P X Y d) := hQ
  have hac : biased P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  have ux := path_data hx
  have uy := path_data hy
  have had : Adapted F (accrued Z (relative S ξ γ X Y u y)) :=
    accrued_adapted Z (relative_meas hS.measurableSet ux.adapted uy.adapted
      ux.predictable uy.predictable)
  have eq := relative_scheme hrange hξ hS hb hf X Y u y
  have hR := BiasedShift.relativeScheme_pred hx hy
  rw [← eq] at hTail hR
  have hw := weighted_events_on_history (R:=relative S ξ γ X Y u y) hrange hy hac hR hfin hC hTail
  refine ⟨hQ,steps_from_finite_clock Z (uy.cadlag.filter_mono hac.ae_le) hfin _ _ _,?_⟩
  intro J l hl hj
  exact transfer uy.adapted uy.cadlag had (hw.shift Z hfin)
    (BiasedShift.cPrime_pos hrange) (BiasedShift.resultC_nonneg hC) hl hj

end Unified.DotTakeover.Segment
