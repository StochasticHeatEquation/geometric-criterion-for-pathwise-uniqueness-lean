import TriHeatGlue
import Unified.LinearInputs16.WalshLine
import Unified.ConvWalsh

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
open Unified.Mild Unified.LinearInputs16 SHEClosed.Joint
open scoped BoundedContinuousFunction CompactlySupported RealInnerProductSpace

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {W : WhiteNoise P F}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible 2 γ}

theorem white_ramp_good (Q : ℝ≥0) (f : ℝ →ᵇ ℝ) : Good (onTime Q (ramp Q f)) := by
  refine ⟨?_,(Q:ℝ) * ‖f‖,fun z => ?_⟩
  · have e : onTime Q (ramp Q f) =
        (Prod.fst ⁻¹' Ioc 0 Q).indicator (fun z : ℝ≥0 × ℝ => ((Q:ℝ)-z.1)*f z.2) := by
      funext z
      by_cases h : z.1 ∈ Ioc 0 Q <;> simp [onTime,ramp,h]
    rw [e]
    exact (show Measurable (fun z : ℝ≥0 × ℝ => ((Q:ℝ)-z.1)*f z.2) by
      fun_prop).indicator (measurableSet_Ioc.preimage measurable_fst)
  unfold onTime
  by_cases h : z.1 ∈ Ioc 0 Q
  · have hz : (z.1:ℝ) ≤ Q := h.2
    rw [indicator_of_mem h,ramp,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz)]
    exact mul_le_mul (sub_le_self _ z.1.coe_nonneg) (f.norm_coe_le_norm _) (norm_nonneg _) Q.coe_nonneg
  rw [indicator_of_notMem h,norm_zero]
  positivity

theorem white_ramp_eval (Q : ℝ≥0) (f : ℝ →ᵇ ℝ) {s : ℝ≥0} (hs : 0 < s) (y : ℝ) :
    onTime Q (ramp Q f) (s,y) = max ((Q:ℝ) - s) 0 * f y := by
  by_cases h : s ≤ Q
  · simp [onTime,ramp,hs,h]
  have e : (Q:ℝ) ≤ s := le_of_not_ge h
  simp [onTime,hs,h,max_eq_right (sub_nonpos.mpr e)]

omit m in
theorem white_ramp_field {Q S : ℝ≥0} (ht : Q ≤ S) {x : Conv.Space} {f : ℝ →ᵇ ℝ}
    (ha : ∀ s ∈ Ioc (0:ℝ≥0) S, ∀ y, ⟪x,Conv.atom S s y⟫ = max ((Q:ℝ) - s) 0 * f y)
    (v : Paths.Field Ω) :
    (fun s ω y => ⟪x,Tail.window 0 S (Conv.integrand S 1 v) s ω y⟫) =
      stopField (Group16Stop.liftTime (fun _ => Q))
        (Gaussian.integrand 1 v (onTime Q (ramp Q f))) := by
  funext s ω y
  unfold Tail.window stopField Group16Stop.liftTime
  simp only [WithTop.coe_le_coe]
  by_cases hs : s ∈ Ioc 0 S
  · rw [ite_eq_left hs,Conv.integrand,real_inner_smul_right,ha s hs y]
    simp only [hs.1,true_and]
    by_cases h : s ≤ Q
    · rw [ite_eq_left h,Gaussian.integrand,white_ramp_eval Q f hs.1,mul_comm]
    have e : (Q:ℝ) ≤ s := le_of_not_ge h
    rw [ite_eq_right h,max_eq_right (sub_nonpos.mpr e),zero_mul,mul_zero]
  have e : ¬ (0 < s ∧ s ≤ Q) := fun h => hs ⟨h.1,h.2.trans ht⟩
  rw [ite_eq_right hs,inner_zero_right,ite_eq_right e]

/-- The projected integral and the recorded ramp are driven by the original W. -/
theorem white_ramp_projection {Q S : ℝ≥0} (ht : Q ≤ S) {x : Conv.Space} {f : ℝ →ᵇ ℝ}
    (ha : ∀ s ∈ Ioc (0:ℝ≥0) S, ∀ y, ⟪x,Conv.atom S s y⟫ = max ((Q:ℝ) - s) 0 * f y)
    (g : Gaussian.Multiplier W 1 v)
    (j : (Driver.white W).Integral Conv.basis S (Conv.integrand S 1 v) N) :
    ∀ᵐ ω ∂P, ⟪x,N S ω⟫ = g.noise Q (onTime Q (ramp Q f)) ω := by
  obtain ⟨_,_,j⟩ := j
  obtain ⟨hp,hl,he⟩ := j.scalarize x
  have hg := white_ramp_good Q f
  have hi := WalshLine.stop_local W (Gaussian.predictable_integrand g.predictable 1 hg.1)
    (g.testLocal hg) hp hl (σ := fun _ => Q) (isStoppingTime_const F Q) (fun _ => ht)
    (white_ramp_field ht ha v)
  filter_upwards [he,hi] with ω hω hω'
  rw [hω S,Gaussian.Multiplier.noise,dite_eq_left hg,hω']

#print axioms white_ramp_projection
end SHEUnified.TriHeat
