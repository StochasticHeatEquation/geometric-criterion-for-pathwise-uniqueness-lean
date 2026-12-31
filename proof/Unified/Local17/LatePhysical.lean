import Unified.Local17.LateVisits
import Unified.Local17.ZoomRead

open Unified
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Physical


universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {p : Measure Ω} {G : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {K : Law} {k b M C D r : ℝ} {F : Filtration ℕ m}

def levels (k b : ℝ) (X : Paths.Process Ω) (x : ℝ) (i : ℕ) (ω : Ω) :=
  focus (b^i) k x (X (1-b^i).toNNReal ω)

theorem translated_focus (k x : ℝ) :
    focus 1 k x (Cover11.translated 0) = Cover11.translated x := by
  apply Subtype.ext
  change ENNReal.ofReal ((1:ℝ)^(-k-1/2)) •
    (Measure.dirac (-(0:ℝ))).map (fun z => (z-x)/Real.sqrt 1) = Measure.dirac (-x)
  rw [Measure.map_dirac' (by fun_prop)]
  simp

/-- Event form of the original transition, tested after applying focus. -/
theorem focused_transition (ad : Adapted G X) (tr : ∀ t, Shift.Transition p G X t (K t))
    (s t : ℝ≥0) (d k x : ℝ) {A : Set Ω} (ha : MeasurableSet[G s] A)
    {f : FM → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ ω in A, f (focus d k x (X (s+t) ω)) ∂p) =
      ∫⁻ ω in A, ∫⁻ ν, f ν ∂(K t (X s ω)).map (focus d k x) ∂p := by
  have e : (p.restrict A).map (X (s+t)) = ((p.restrict A).map (X s)).bind (K t) :=
    tr t (τ:=fun _ => s) (isStoppingTime_const G s) A (by
      rw [IsStoppingTime.measurableSpace_const]
      exact ha)
  have h : Measurable (fun y => f (focus d k x y)) := mf.comp (focus_meas d k x)
  rw [← lintegral_map h (show Measurable (X (s+t)) from ad.measurable),e,
    Measure.lintegral_bind (K t).measurable.aemeasurable h.aemeasurable,
    lintegral_map (h.lintegral_kernel (κ:=K t)) (show Measurable (X s) from ad.measurable)]
  apply lintegral_congr
  intro ω
  rw [lintegral_map mf (focus_meas _ _ _)]

theorem centered_step (hb : b ∈ Ioo (0:ℝ) 1) (sc : scaling K k)
    (i : ℕ) (x : ℝ) (μ : FM) :
    (K (b^i*(1-b)).toNNReal μ).map (focus (b^(i+1)) k x) =
      full K k b (focus (b^i) k x μ) := by
  have hc := pow_pos hb.1 i
  have e := sc (b^i) (b^i*(1-b)) x hc (mul_nonneg hc.le (sub_nonneg.mpr hb.2.le))
    (mul_le_of_le_one_right hc.le (sub_le_self _ hb.1.le)) μ
  rw [mul_div_cancel_left₀ _ hc.ne'] at e
  rw [full, Kernel.map_apply _ (focus_meas _ _ _), ← e,
    Measure.map_map (focus_meas _ _ _) (focus_meas _ _ _),pow_succ]
  exact congrArg (Measure.map · _) (funext (Zoom.focus_center hb.1 hc k x)).symm

theorem centered_chain
    (hb : b ∈ Ioo (0:ℝ) 1) (sc : scaling K k)
    (ad : Adapted G X) (tr : ∀ t, Shift.Transition p G X t (K t))
    (past : ∀ i, F i = G (1-b^i).toNNReal)
    (initial : ∀ᵐ ω ∂p, X 0 ω = Cover11.translated 0) (x : ℝ) :
    CenterChain p F (levels k b X x) (full K k b) (Cover11.translated x) := by
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [past]
    exact (focus_meas _ _ _).comp (ad _)
  · filter_upwards [initial] with ω hω
    simp only [levels,pow_zero,sub_self,Real.toNNReal_zero,hω,translated_focus]
  intro i A ha f mf
  rw [past] at ha
  have e := focused_transition ad tr _ (b^i*(1-b)).toNNReal (b^(i+1)) k x ha mf
  have ht : (1-b^i).toNNReal + (b^i*(1-b)).toNNReal = (1-b^(i+1)).toNNReal := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr (pow_le_one₀ hb.1.le hb.2.le))
      (mul_nonneg (pow_nonneg hb.1.le _) (sub_nonneg.mpr hb.2.le))]
    congr 1
    ring
  rw [ht] at e
  refine e.trans (lintegral_congr fun ω => ?_)
  rw [centered_step hb sc]
  rfl

end Unified.Local17.Physical

#check Unified.Local17.Physical.levels
#print axioms Unified.Local17.Physical.levels
#check Unified.Local17.Physical.translated_focus
#print axioms Unified.Local17.Physical.translated_focus
#check Unified.Local17.Physical.focused_transition
#print axioms Unified.Local17.Physical.focused_transition
#check Unified.Local17.Physical.centered_step
#print axioms Unified.Local17.Physical.centered_step
#check Unified.Local17.Physical.centered_chain
#print axioms Unified.Local17.Physical.centered_chain
