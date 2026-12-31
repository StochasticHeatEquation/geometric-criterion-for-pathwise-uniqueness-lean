import Actual.EndpointNoise
import Unified.Local16.Generator
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Forward

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
    {I : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ} {A : ℝ}
    {s t : ℝ≥0} {B : Set Ω} [F.IsComplete P] [F.IsRightContinuous]

/-- Exact conditional expectation generator of an actual compensated stable
integral with a nonnegative predictable amplitude and one-sided pathwise bound.
No martingale generator identity or expected clock is assumed. -/
theorem stable_scalar_generator (hi : Compensated D (driver H) I)
    (hn : ∀ ω s y, 0 ≤ H ω s y)
    (hb : ∀ᵐ ω ∂P, ∀ t, -I t ω ≤ A)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a H
    let Y := fun r ω => ENNReal.ofReal (Real.exp (-(A+I r ω)))
    (∫⁻ ω in B, Y t ω ∂P) = (∫⁻ ω in B, Y s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, Y r ω * ENNReal.ofReal ((f (r,ω)).toReal)
        ∂P ∂timeMeasure := by
  intro f Y
  let L := Laplace.density a (driver H) I
  let Z := gapTransform a H I 1
  let k := ENNReal.ofReal (Real.exp (-A))
  have hnon (z : Ω × Point) : 0 ≤ driver H z := mul_nonneg (hn _ _ _) (le_max_right ..)
  obtain ⟨hm,_⟩ := bounded_laplace hi hnon hb
  have hi' : Compensated D (fun z => (1:ℝ) * driver H z) I := by simpa using hi
  have he (r) : L r =ᵐ[P] Z r := by
    filter_upwards [driver_area (c:=(1:ℝ)) (by norm_num) hn (signed_driver_section hi.predictable) hi' r]
      with ω hw
    simp only [one_mul,Real.one_rpow] at hw
    simp [L,Laplace.density,Z,gapTransform,hw]
  have ha (r) : Measurable[F r] (Z r) := by
    intro S hS
    apply Filtration.IsComplete.measurableSet_of_ae_eq ((hm.1 r).measurable hS) (μ:=P)
    filter_upwards [he r] with ω hw
    change Z r ω ∈ S ↔ L r ω ∈ S
    rw [hw]
  have hmZ : Martingale Z F P := hm.congr (fun r => (ha r).stronglyMeasurable) he
  have hnonZ : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω :=
    ae_of_all _ fun _ _ => (Real.exp_pos _).le
  have hz : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    filter_upwards [SHEClosed.Actual.initial_jump hi] with ω hw
    simp [Z,gapTransform,hw,amplitudeClock]
  have hfin : ∀ᵐ ω ∂P, cum (fun r => f (r,ω)) t < ∞ := by
    filter_upwards [hi.localCost t] with ω hw
    change amplitudeClock a H 0 t ω < ∞
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hw
  have hf : Measurable[F.predictable] f := rate_predictable a hi.predictable
  let V := fun r ω => ENNReal.ofReal (Z r ω) * clockE f 1 (r,ω)
  have hV : (∫⁻ ω in B, V t ω ∂P) = (∫⁻ ω in B, V s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, V r ω * ENNReal.ofReal ((f (r,ω)).toReal)
        ∂P ∂timeMeasure := by
    simpa only [one_mul] using unwind hmZ hnonZ hz hst hB hf (by norm_num : 0 ≤ (1:ℝ)) hfin
  have hk : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hv (r ω) : k * V r ω = Y r ω := by
    change ENNReal.ofReal (Real.exp (-A)) *
      (ENNReal.ofReal (Real.exp (-((1:ℝ)*I r ω) - (1:ℝ)^a.val * (amplitudeClock a H 0 r ω).toReal)) *
       ENNReal.ofReal (Real.exp (1 * (amplitudeClock a H 0 r ω).toReal))) = _
    simp only [Real.one_rpow,one_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,← Real.exp_add]
    unfold Y
    congr 2
    ring
  have hh := congrArg (k * ·) hV
  simp only [mul_add,← lintegral_const_mul' _ _ hk,← mul_assoc,hv] at hh
  exact hh

end G04.Dual.Forward
#print axioms G04.Dual.Forward.stable_scalar_generator
