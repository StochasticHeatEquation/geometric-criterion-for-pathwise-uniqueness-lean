import L14Increment.Tested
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

variable {U : Type} [MeasurableSpace U] [TopologicalSpace U]
  [TopologicalSpace.MetrizableSpace U] [BorelSpace U] {H : Ω → U} {w v : Ω → ℝ}

structure UnitTest (P : Measure Ω) (w : Ω → ℝ) : Prop where
  meas : Measurable w
  range : ∀ᵐ ω ∂P, w ω ∈ Icc (0:ℝ) 1

namespace UnitTest
theorem int (h : UnitTest P w) : Integrable w P :=
  Integrable.of_bound h.meas.aestronglyMeasurable 1 (h.range.mono fun _ e => by
    rw [Real.norm_of_nonneg e.1]; exact e.2)

theorem nonneg (h : UnitTest P w) : 0 ≤ᵐ[P] w := h.range.mono fun _ e => e.1

theorem finite (h : UnitTest P w) : IsFiniteMeasure (P.withDensity (fun ω => ENNReal.ofReal (w ω))) :=
  ⟨by rw [withDensity_apply _ .univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.int h.nonneg]; exact ENNReal.ofReal_lt_top⟩

def mass (h : UnitTest P w) (H : Ω → U) : FiniteMeasure U :=
  haveI := h.finite
  ⟨(P.withDensity (fun ω => ENNReal.ofReal (w ω))).map H,inferInstance⟩

theorem evaluate (h : UnitTest P w) (hm : Measurable H) {A : Set U} (ha : MeasurableSet A) :
    (h.mass H : Measure U) A = ENNReal.ofReal (∫ ω in H ⁻¹' A, w ω ∂P) := by
  change (P.withDensity (fun ω => ENNReal.ofReal (w ω))).map H A = _
  rw [Measure.map_apply hm ha,withDensity_apply _ (hm ha),
    ofReal_integral_eq_lintegral_ofReal h.int.integrableOn (ae_restrict_of_ae h.nonneg)]

theorem test (h : UnitTest P w) (hm : Measurable H) (g : U →ᵇ ℝ) :
    (∫ z, g z ∂(h.mass H : Measure U)) = ∫ ω, w ω * g (H ω) ∂P := by
  change (∫ z, g z ∂(P.withDensity (fun ω => ENNReal.ofReal (w ω))).map H) = _
  rw [integral_map hm.aemeasurable g.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h.nonneg] with ω hω
  rw [ENNReal.toReal_ofReal hω,smul_eq_mul]

theorem test_iff (hw : UnitTest P w) (hv : UnitTest P v) (hm : Measurable H) :
    (∀ g : U →ᵇ ℝ, ∫ ω, w ω * g (H ω) ∂P = ∫ ω, v ω * g (H ω) ∂P) ↔
    ∀ A : Set U, MeasurableSet A →
      ∫ ω in H ⁻¹' A, w ω ∂P = ∫ ω in H ⁻¹' A, v ω ∂P := by
  constructor
  · intro e A ha
    have em : hw.mass H = hv.mass H := FiniteMeasure.ext_of_forall_integral_eq fun g =>
      (hw.test hm g).trans ((e g).trans (hv.test hm g).symm)
    have eq := congrArg (fun M : FiniteMeasure U => ((M : Measure U) A).toReal) em
    simp only [hw.evaluate hm ha,hv.evaluate hm ha,ENNReal.toReal_ofReal
      (integral_nonneg_of_ae (ae_restrict_of_ae (s:=H ⁻¹' A) hw.nonneg)),ENNReal.toReal_ofReal
      (integral_nonneg_of_ae (ae_restrict_of_ae (s:=H ⁻¹' A) hv.nonneg))] at eq
    exact eq
  · intro e g
    have em : (hw.mass H : Measure U) = (hv.mass H : Measure U) := by
      ext A ha
      rw [hw.evaluate hm ha,hv.evaluate hm ha,e A ha]
    rw [← hw.test hm g,← hv.test hm g,em]

end UnitTest
end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.UnitTest.int
#print axioms SHEUnified.L14Increment.Passage.UnitTest.test_iff
