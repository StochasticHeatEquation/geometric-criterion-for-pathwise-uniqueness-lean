import Unified.LinearInputs16.MarkScalarActual
import Unified.MildRestart
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.MarkScalarActual
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop Unified.Stable
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {a : Stable.Index} {S : Set Point} {V : Set ℝ}
    {f g : ScalarField Ω} {σ : Ω → ℝ≥0}

theorem source_stop (S : Set Point) (T : ℝ≥0) (f : ScalarField Ω) (σ : Ω → ℝ≥0)
    (z : Ω × Point) :
    source S T (stopField (liftTime σ) f) z =
      if (z.2.1 : WithTop ℝ≥0) ≤ liftTime σ z.1 then source S T f z else 0 := by
  have eq1 : source S T f z =
      (S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T).indicator
        (fun p : Point => f p.1 z.1 p.2.1 * max p.2.2 0) z.2 := rfl
  have eq2 : source S T (stopField (liftTime σ) f) z =
      (S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T).indicator
        (fun p : Point => stopField (liftTime σ) f p.1 z.1 p.2.1 * max p.2.2 0) z.2 := rfl
  rw [eq1,eq2]
  by_cases hm : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
  · have hp : 0 < z.2.1 := hm.2.1
    rw [indicator_of_mem hm, indicator_of_mem hm]
    simp only [stopField,hp,true_and]
    split <;> simp_all
  · rw [indicator_of_notMem hm,indicator_of_notMem hm]
    split <;> rfl

theorem compensated_stop {N : MarkedPRM a P F} {I J : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (source S T f) I)
    (hj : Compensated N (source S T (stopField (liftTime σ) f)) J)
    (hs : IsStoppingTime F (liftTime σ)) :
    ∀ᵐ ω ∂P, ∀ t, J t ω = I (min (σ ω) t) ω := by
  let h := hi.sub (hi.after_stop (τ := σ) hs)
  have hcut : source S T f - (later σ).indicator (source S T f) =
      source S T (stopField (liftTime σ) f) := by
    funext z
    simp only [Pi.sub_apply,source_stop, liftTime, WithTop.coe_le_coe]
    by_cases hz : z.2.1 ≤ σ z.1
    · have hm : z ∉ later σ := not_lt.mpr hz
      rw [indicator_of_notMem hm, sub_zero, ite_eq_left hz]
    · have hm : z ∈ later σ := lt_of_not_ge hz
      rw [indicator_of_mem hm, sub_self, ite_eq_right hz]
  have hproc : I - (fun t ω => I t ω - I (min (σ ω) t) ω) =
      (fun t ω => I (min (σ ω) t) ω) := by
    funext t ω
    simp only [Pi.sub_apply, sub_sub_cancel]
  change Compensated N (source S T f - (later σ).indicator (source S T f))
    (I - (fun t ω => I t ω - I (min (σ ω) t) ω)) at h
  rw [hcut,hproc] at h
  exact hj.unique h

variable (N : MarkedPRM a P F) (hS : MeasurableSet S) (hv : MeasurableSet V)
    (hv2 : variance a V ≠ ∞) (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)

open Classical in
def scalar (T : ℝ≥0) (f : ScalarField Ω) : ℝ≥0 → Ω → ℝ :=
  if h : FieldL2 P F T f then (scalar_exists N h hS hv hv2 hSV).choose else 0

theorem scalar_eq (h : FieldL2 P F T f) :
    scalar N hS hv hv2 hSV T f = (scalar_exists N h hS hv hv2 hSV).choose := by
  rw [scalar,dif_pos h]

theorem scalar_spec (h : FieldL2 P F T f) :
    Compensated N (source S T f) (scalar N hS hv hv2 hSV T f) ∧
      Adapted F (scalar N hS hv hv2 hSV T f) ∧
      Measurable (Function.uncurry (scalar N hS hv hv2 hSV T f)) ∧
      ∀ ω, IsCadlag (fun t => scalar N hS hv hv2 hSV T f t ω) := by
  rw [scalar_eq N hS hv hv2 hSV h]
  exact (scalar_exists N h hS hv hv2 hSV).choose_spec

theorem scalar_stopped (h : FieldL2 P F T f) (hs : IsStoppingTime F (liftTime σ))
    (ht : ∀ ω, σ ω ≤ T) :
    ∀ᵐ ω ∂P, scalar N hS hv hv2 hSV T (stopField (liftTime σ) f) T ω =
      scalar N hS hv hv2 hSV T f (σ ω) ω := by
  have hg : FieldL2 P F T (stopField (liftTime σ) f) := by
    have hp := h.pred.stopField hs
    refine ⟨hp,?_⟩
    filter_upwards [h.mem] with ω hw
    refine hw.mono (slice_meas (show Tail.Pred F _ from hp) ω).aestronglyMeasurable ?_
    filter_upwards with p
    simp only [slice,stopField]
    split <;> simp
  filter_upwards [compensated_stop
    (scalar_spec N hS hv hv2 hSV h).1 (scalar_spec N hS hv hv2 hSV hg).1 hs]
    with ω hw
  rw [hw T,min_eq_left (ht ω)]

theorem scalar_finite_bound (h : FieldL2 P F T f)
    (hfin : (∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞) :
    (∫⁻ ω, ‖scalar N hS hv hv2 hSV T f T ω‖ₑ ^ 2 ∂P) ≤
      variance a V * ∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P :=
  scalar_bound (scalar_spec N hS hv hv2 hSV h).1 h hS hv hv2 hSV hfin

end Unified.LinearInputs16.MarkScalarActual

#print axioms Unified.LinearInputs16.MarkScalarActual.source_stop
#print axioms Unified.LinearInputs16.MarkScalarActual.compensated_stop
#print axioms Unified.LinearInputs16.MarkScalarActual.scalar_spec
#print axioms Unified.LinearInputs16.MarkScalarActual.scalar_stopped
#print axioms Unified.LinearInputs16.MarkScalarActual.scalar_finite_bound
