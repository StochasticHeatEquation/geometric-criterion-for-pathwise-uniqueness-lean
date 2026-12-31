import Unified.DotTakeover.GroupSegmentMatched

/- Apply L05's actual conditional probability theorem before taking
   the dyadic maximum. The crossing tail is provided by L28. -/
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

variable [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F a}

theorem bare_of_compensated (hrange : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (hC : 0 ≤ C)
    (hTail : BiasedShift.CompensatedTail Z (biased P X Y d)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C) :
    BareConditional (biased P X Y d) F Y (relative S ξ γ X Y u y) a (scaling a γ)
      (BiasedShift.c a γ) (BiasedShift.cPrime a γ) (BiasedShift.K a γ) (BiasedShift.resultC a γ C) := by
  intro r s δ D hs hδ hT hD x hx1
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
  have upper := BiasedShift.biased_shift_conditional_probability hrange hx hy ho hd he
    hC hTail hb' ht ht' ht2 hlo hD.2 hx1
  let E := weightedEvent Y (relative S ξ γ X Y u y) a (scaling a γ)
    (BiasedShift.c a γ) (BiasedShift.K a γ) r s δ D x
  let E' := BiasedShift.failure Y r b t a γ D x
    (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y)
  have ac : biased P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  have eq : E.indicator (fun _ => (1:ℝ)) =ᵐ[biased P X Y d] E'.indicator (1:Ω → ℝ) := by
    filter_upwards [(path_data hy).cadlag.filter_mono ac.ae_le] with w hw
    have e : w ∈ E ↔ w ∈ E' := by
      have eu := weighted_failure (r:=r) (a:=a) (γ:=γ) (x:=x)
        (R:=relative S ξ γ X Y u y) hb' hd' hw
      rw [relative_scheme hrange hξ hS hb hf X Y u y,bs,te] at eu
      exact eu
    by_cases hem : w ∈ E
    · rw [indicator_of_mem hem,indicator_of_mem (e.mp hem)]
      rfl
    rw [indicator_of_notMem hem,indicator_of_notMem (mt e.mpr hem)]
  filter_upwards [condExp_congr_ae (m:=F r) eq,upper] with w hw hu
  refine hw.trans_le (hu.trans_eq ?_)
  rw [te]
  ring

theorem segments_of_compensated (hrange : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (hC : 0 ≤ C)
    (hTail : BiasedShift.CompensatedTail Z (biased P X Y d)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C) :
    ∀ J l : ℕ, 1 ≤ l → l ≤ J →
      Result (biased P X Y d) F Y (accrued Z (relative S ξ γ X Y u y)) (scaling a γ)
        (BiasedShift.c a γ) (BiasedShift.cPrime a γ) (BiasedShift.K a γ) (BiasedShift.resultC a γ C) J l :=
  segment_of_single_segment hξ hS hb hf hx hy ho hd he (BiasedShift.c_pos hrange)
    (BiasedShift.cPrime_pos hrange) (BiasedShift.K_pos hrange) (BiasedShift.resultC_nonneg hC)
    (bare_of_compensated hrange hξ hS hb hf hx hy ho hd he hC hTail)

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.bare_of_compensated
#print axioms Unified.DotTakeover.Segment.segments_of_compensated
