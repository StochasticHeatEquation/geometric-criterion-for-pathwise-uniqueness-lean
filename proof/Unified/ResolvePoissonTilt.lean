import Unified.ResolvePoissonFlow
import Unified.ResolveCharge

/-! The backward heat tilt for the stable random-start equation. The pathwise
bound uses right continuity of the driving integral and fixed-time positivity
of the measure pairing, without a common spatial density version. -/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified

open Stable Mild Resolve

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {I : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} {r γ : ℝ} {u : Paths.Field Ω} {f : Probe}
  {ξ : Ω → State} {X : Paths.Process Ω} [F.IsComplete P] [F.IsRightContinuous]

namespace Resolve

theorem flowMark_pos (h : Shift.JumpStart D γ ξ X u) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark γ u f r T) I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ Gaussian.pair (ξ ω) (f.flow r).f + I t ω := by
  let d := fun ω => Gaussian.pair (ξ ω) (f.flow r).f
  let J := D.integral hi.localCost hi.predictable
  have he := hi.isIntegral.unique (D.integral_spec hi.localCost hi.predictable)
  have hp (s : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ d ω + J (min s T) ω := by
    filter_upwards [flowMark_pair h hT hi (min_le_right s T),he] with ω hw hj
    change 0 ≤ Gaussian.pair (ξ ω) (f.flow r).f + D.integral _ _ _ _
    rw [← hj,← hw]
    exact (f.flow _).pair_nonneg _
  filter_upwards [he,hp T,ae_all_iff.mpr (fun n => hp (denseSeq ℝ≥0 n))] with ω hw hω hn t ht
  change 0 ≤ d ω + I t ω
  rw [hw t]
  change 0 ≤ d ω + J t ω
  rcases ht.eq_or_lt with ht|ht
  · simpa [ht] using hω
  by_contra! hlt
  have hc : ContinuousWithinAt (fun s => d ω + J s ω) (Ioi t) t :=
    continuousWithinAt_const.add ((D.integral_cadlag hi.localCost hi.predictable ω).isRightContinuous t)
  have hl : ∀ᶠ s in 𝓝[>] t, d ω + J s ω < 0 := hc.eventually (gt_mem_nhds hlt)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  obtain ⟨_,⟨i,rfl⟩,hl',hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between
    (lt_min (show t < b from hb) ht)
  have hx := hn i
  rw [min_eq_left (lt_min_iff.mp hu).2.le] at hx
  exact (not_lt.mpr hx) (hb' ⟨hl',(lt_min_iff.mp hu).1⟩)

theorem flowMark_bound (h : Shift.JumpStart D γ ξ X u) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark γ u f r T) I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Laplace.weight a (flowMark γ u f r T) I
      (fun ω => Gaussian.pair (ξ ω) (f.flow r).f) t ω ≤ 1 := by
  filter_upwards [flowMark_pos h hT hi] with ω hw t ht
  rw [Laplace.weight,Real.exp_le_one_iff]
  have hp : 0 ≤ Laplace.area a (flowMark γ u f r T) t ω :=
    integral_nonneg fun _ => Laplace.psi_nonneg _
  linarith [hw t ht]

theorem flowMark_weight (h : Shift.JumpStart D γ ξ X u) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark γ u f r T) I) (ht : t ≤ T) :
    tilt X u a.val (a.val*γ) f r t =ᵐ[P] Laplace.weight a (flowMark γ u f r T) I
      (fun ω => Gaussian.pair (ξ ω) (f.flow r).f) t := by
  filter_upwards [flowMark_pair h hT hi ht,flowMark_area hi ht] with ω hw he
  rw [tilt,Probe.test,hw,Laplace.weight,← Real.exp_add,he,charge_eq]
  congr 1
  ring

end Resolve

theorem Shift.JumpStart.tiltEquation (h : Shift.JumpStart D γ ξ X u) :
    Resolve.TiltEquation P F X u a.val (a.val * γ) := by
  intro f r s t hst ht A hA
  obtain ⟨I,hi,_⟩ := flowMark_terminal h f ht
  have hd : Measurable[F 0] (fun ω => Gaussian.pair (ξ ω) (f.flow r).f) :=
    (f.flow r).pair_measurable.comp h.1.paths.initial_measurable
  have hd0 : ∀ᵐ ω ∂P, 0 ≤ Gaussian.pair (ξ ω) (f.flow r).f :=
    ae_of_all _ fun _ => (f.flow r).pair_nonneg _
  refine (integral_congr_ae (ae_restrict_of_ae (flowMark_weight h ht hi le_rfl))).trans ?_
  exact (hi.weight_event (flowMark_nonneg γ u f r t) hd hd0 (flowMark_bound h ht hi)
    hst le_rfl hA).trans (integral_congr_ae (ae_restrict_of_ae (flowMark_weight h ht hi hst).symm))

end Unified
#print axioms Unified.Shift.JumpStart.tiltEquation
