import L14Increment.PassEvents
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Passage

def mean (v : ℝ → Ω → ℝ) (a b : ℝ) (ω : Ω) : ℝ :=
  (∫ t in Ioc a b, v t ω) / (b-a)

structure ProcessTest (v : ℝ → Ω → ℝ) : Prop where
  meas : Measurable (Function.uncurry v)
  range : ∀ t ω, v t ω ∈ Icc (0:ℝ) 1

namespace ProcessTest
variable {v : ℝ → Ω → ℝ} {a b : ℝ}

theorem unit (h : ProcessTest v) (P : Measure Ω) (hab : a < b) :
    UnitTest P (mean v a b) := by
  have hp := sub_pos.mpr hab
  constructor
  · exact (h.meas.stronglyMeasurable.integral_prod_left'
      (μ:=volume.restrict (Ioc a b))).measurable.div_const _
  · filter_upwards with ω
    refine ⟨div_nonneg (integral_nonneg fun t => (h.range t ω).1) hp.le,
      (div_le_iff₀ hp).mpr ?_⟩
    have mv : Measurable (fun t => v t ω) := h.meas.comp (measurable_id.prodMk measurable_const)
    have iv : IntegrableOn (fun t => v t ω) (Ioc a b) :=
      Integrable.of_bound mv.aestronglyMeasurable 1 (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (h.range t ω).1]; exact (h.range t ω).2)
    have he := integral_mono iv (integrable_const (1:ℝ)) (fun t => (h.range t ω).2)
    simpa only [setIntegral_const,Real.volume_real_Ioc_of_le hab.le,smul_eq_mul,mul_one,
      one_mul] using he

theorem event (h : ProcessTest v) (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (a b : ℝ) :
    (∫ ω in A, mean v a b ω ∂P) =
      (∫ t in Ioc a b, ∫ ω in A, v t ω ∂P) / (b-a) := by
  have hi : Integrable (Function.uncurry v) ((volume.restrict (Ioc a b)).prod (P.restrict A)) :=
    Integrable.of_bound h.meas.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      change ‖v z.1 z.2‖ ≤ 1
      rw [Real.norm_of_nonneg (h.range _ _).1]
      exact (h.range _ _).2)
  rw [integral_integral_swap hi]
  exact integral_div _ _

theorem fixed (h : ProcessTest v) (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (hab : a < b) {c : ℝ}
    (he : ∀ t ∈ Ioc a b, ∫ ω in A, v t ω ∂P = c) :
    ∫ ω in A, mean v a b ω ∂P = c := by
  rw [h.event P A a b,setIntegral_congr_fun measurableSet_Ioc he,setIntegral_const,
    Real.volume_real_Ioc_of_le hab.le,smul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne'

end ProcessTest
end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.ProcessTest.unit
#print axioms SHEUnified.L14Increment.Passage.ProcessTest.event
#print axioms SHEUnified.L14Increment.Passage.ProcessTest.fixed
