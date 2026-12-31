import Unified.Local17.WindowBridge

/-! A lower tail at b propagates to each intermediate scale by the
nonnegative narrow mean. No maximal theorem, clock or return estimate. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def narrowTail (z : ℝ) := {ξ : FM | moment ξ 1 ≤ z/2}

theorem tail_meas (z : ℝ) : MeasurableSet (narrowTail z) :=
  measurableSet_le (moment_meas zero_lt_one) measurable_const

theorem tail_nonneg (ν : FM) (t : ℝ) : 0 ≤ moment ν t :=
  integral_nonneg fun _ => heatKernel_nonneg _ _

theorem tail_half {p : Measure FM} [IsProbabilityMeasure p] {z : ℝ}
    (hz : 0 < z) (i : Integrable (fun ξ => moment ξ 1) p)
    (e : (∫ ξ, moment ξ 1 ∂p) ≤ z/4) :
    1/2 ≤ p.real (narrowTail z) := by
  have h : z/2 * p.real (narrowTail z)ᶜ ≤ ∫ ξ in (narrowTail z)ᶜ, moment ξ 1 ∂p :=
    setIntegral_ge_of_const_le_real (tail_meas z).compl (measure_ne_top _ _)
      (fun _ h => (lt_of_not_ge h).le) i.integrableOn
  have a := h.trans ((setIntegral_le_integral i (ae_of_all _ fun ξ => tail_nonneg ξ 1)).trans e)
  rw [measureReal_compl (tail_meas z),probReal_univ] at a
  exact le_of_mul_le_mul_left (by linarith : z*(1/2) ≤ z*p.real (narrowTail z)) hz

theorem tail_transfer {Q R : Kernel FM FM} {μ : FM} {z D : ℝ}
    (hq : IsProbabilityMeasure (Q μ)) (hr : ∀ ν, IsProbabilityMeasure (R ν))
    (hc : IsProbabilityMeasure ((R ∘ₖ Q) μ)) (hz : 0 < z) (hd : 0 < D)
    (narrow : ∀ ν, Integrable (fun ξ => moment ξ 1) (R ν) ∧
      (∫ ξ, moment ξ 1 ∂R ν) ≤ D * moment ν 1) :
    (Q μ).real (narrowTail (z/(2*D))) ≤ 2 * ((R ∘ₖ Q) μ).real (narrowTail z) := by
  let f := (narrowTail z).indicator (1 : FM → ℝ)
  let g := (narrowTail (z/(2*D))).indicator (1 : FM → ℝ)
  have fi : Integrable f ((R ∘ₖ Q) μ) := (integrable_const (1:ℝ)).indicator (tail_meas _)
  have gi : Integrable g (Q μ) := (integrable_const (1:ℝ)).indicator (tail_meas _)
  rw [← integral_indicator_one (tail_meas (z/(2*D))),← integral_indicator_one (tail_meas z),
    Kernel.integral_comp fi, ← integral_const_mul]
  refine integral_mono gi (fi.integral_comp.const_mul 2) ?_
  intro ν
  let _ : IsProbabilityMeasure (R ν) := hr ν
  change g ν ≤ 2 * ∫ ξ, (narrowTail z).indicator (1 : FM → ℝ) ξ ∂R ν
  rw [integral_indicator_one (tail_meas z)]
  unfold g
  by_cases h : ν ∈ narrowTail (z/(2*D))
  · rw [indicator_of_mem h,Pi.one_apply]
    change moment ν 1 ≤ z/(2*D)/2 at h
    have a : D * moment ν 1 ≤ z/4 := by
      have t := (le_div_iff₀ (by positivity : 0 < 2*D)).mp
        ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp h)
      linarith
    obtain ⟨i,e⟩ := narrow ν
    linarith [tail_half hz i (e.trans a)]
  · rw [indicator_of_notMem h]
    exact mul_nonneg (by norm_num) measureReal_nonneg

end Unified.Local17.Physical

#check Unified.Local17.Physical.narrowTail
#print axioms Unified.Local17.Physical.narrowTail
#check Unified.Local17.Physical.tail_meas
#print axioms Unified.Local17.Physical.tail_meas
#check Unified.Local17.Physical.tail_nonneg
#print axioms Unified.Local17.Physical.tail_nonneg
#check Unified.Local17.Physical.tail_half
#print axioms Unified.Local17.Physical.tail_half
#check Unified.Local17.Physical.tail_transfer
#print axioms Unified.Local17.Physical.tail_transfer
