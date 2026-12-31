import DS5GateInputs09
import Unified.ClockCutoff
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Couple.Lip
open DS5.Box (area fld)
open DS5.Gauss (rect)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal
namespace DS5.Gate09
set_option maxHeartbeats 1900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} {γ ξ : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}

def cutField (C : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω) :=
  rect.carrier.indicator (fun p => C * slice H z p)

theorem plane_data (C : ℝ) (pred : PredictableField G H)
    (sq : LocallySquareIntegrable P H) :
    ScalarData P G 1 none (cutField C H) := by
  have mh : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) :=
    Measurable.mono pred (MeasurableSpace.prod_mono (predictable_le_ambient G) le_rfl) le_rfl
  have mp : Measurable (fun z : Ω × Plane => slice H z.1 z.2) :=
    mh.comp (((measurable_real_toNNReal.comp measurable_snd.fst).prodMk
      measurable_fst).prodMk measurable_snd.snd)
  have h2 : ∀ᵐ z ∂P, MemLp (fun p => C * slice H z p) 2 (Clock.spaceTime 1) := by
    filter_upwards [sq 1] with z hz
    have mm : Measurable (slice H z) := mp.comp (measurable_const.prodMk measurable_id)
    have m2 := mm.pow_const (2:ℕ)
    apply MemLp.const_mul
    apply (memLp_two_iff_integrable_sq mm.aestronglyMeasurable).mpr
    refine ⟨m2.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def,Clock.spaceTime,lintegral_prod _ m2.eNorm.aemeasurable]
    exact lt_top_iff_ne_top.mpr hz
  refine ⟨?_,?_,?_,?_,?_⟩
  · have e : Function.uncurry (cutField C H) =
        (Prod.snd ⁻¹' rect.carrier).indicator (fun z : Ω × Plane => C * slice H z.1 z.2) := by
      funext z
      by_cases h : z.2 ∈ rect.carrier <;> simp [Function.uncurry,cutField,h]
    rw [e]
    exact (measurable_const.mul mp).indicator (measurable_snd rect.measurable)
  · intro r hr z
    by_cases hm : (r,z) ∈ rect.carrier
    · simp only [cutField,indicator_of_mem hm,slice]
      exact measurable_const.mul ((pred.measurable_section r.toNNReal).comp
        (measurable_id.prodMk measurable_const))
    simp only [cutField,indicator_of_notMem hm]
    exact measurable_const
  · exact ae_of_all _ fun _ => ae_of_all _ fun p hp => (hp (mem_univ _)).elim
  · have hf : Clock.spaceTime 1 rect.carrier ≠ ∞ := by
      rw [Clock.spaceTime,Measure.restrict_prod_eq_prod_univ,← Measure.volume_eq_prod]
      exact ne_top_of_le_ne_top rect.finiteVolume (Measure.restrict_le_self _)
    filter_upwards [h2] with z hz
    letI : IsFiniteMeasure ((Clock.spaceTime 1).restrict rect.carrier) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
    exact (integrable_indicator_iff rect.measurable).mpr ((hz.restrict _).integrable (by norm_num))
  exact h2.mono fun _ hz => hz.indicator rect.measurable.nullMeasurableSet

theorem forcing_eq (X : Paths.Process Ω) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hl : γ ≤ 1) :
    forcing ξ γ (leftDensity X) =
      cutField (Real.sqrt 2 / Real.sqrt (area.real univ)) (DotCM.tested ξ γ X (Clock.test 1)) := by
  funext z p
  by_cases mem : p ∈ rect.carrier
  · have hp : |p.2| ≤ 1/4 := abs_le.mpr mem.2
    have h₁ : Clock.test 1 p.2 = 1 := Clock.test_core (by norm_num; linarith)
    have hpos := (DS5.Moments.amp_bounds hξ.le hγ hl (leftDensity X p.1.toNNReal z p.2).coe_nonneg).1
    rw [forcing,cutField,indicator_of_mem mem,indicator_of_mem mem,slice,
      DotCM.tested_eq,h₁,one_mul,DS5.Mass.density,DS5.Gauss.b,fld,
      max_eq_left (mul_nonneg (by positivity) hpos)]
    unfold DS5.Moments.amp
    rw [max_comm]
  rw [forcing,cutField,indicator_of_notMem mem,indicator_of_notMem mem]

#print axioms plane_data
#print axioms forcing_eq
end DS5.Gate09
