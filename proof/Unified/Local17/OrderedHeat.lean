import Unified.Local17.UnitMean
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-! Signed variation on ordered pairs reduces to a difference. Unit
heat means therefore control the exact distance in the smoothing norm,
without demanding an independently centered difference process. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem variation_add_of_order {μ ν : FM} (h : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) :
    (variation μ ν : Measure ℝ) + (ν : Measure ℝ) = (μ : Measure ℝ) := by
  change ((μ : Measure ℝ).toSignedMeasure - (ν : Measure ℝ).toSignedMeasure).totalVariation +
    (ν : Measure ℝ) = _
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart,Measure.sub_eq_zero_of_le h,
    add_zero,Measure.sub_add_cancel_of_le h]

theorem ordered_variation {μ ν : FM} (h : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    {t : ℝ} (ht : 0 < t) :
    moment (variation μ ν) t = moment μ t - moment ν t := by
  have e := variation_add_of_order h
  apply eq_sub_iff_add_eq.mpr
  unfold moment
  rw [← integral_add_measure (moment_int _ ht) (moment_int _ ht),e]

variable {K : Law} {k s : ℝ} {μ ν : FM} {Ω : Type*} [MeasurableSpace Ω]
    {p : Measure Ω} {U V' : Ω → FM}

theorem output_mean (hs : 0 < s) (h : heatRead K s μ)
    (mu : Measurable U) (u : p.map U = full K k s μ) :
    Integrable (fun ω => moment (U ω) 128) p ∧
    (∫ ω, moment (U ω) 128 ∂p) = s ^ (-k) * moment μ (1+127*s) := by
  have m := moment_meas (by norm_num : (0:ℝ)<128)
  have e := wide_short h hs k
  rw [← u,integrable_map_measure m.aestronglyMeasurable mu.aemeasurable,
    integral_map mu.aemeasurable m.aestronglyMeasurable] at e
  exact e

theorem distance_mean (hs : s ∈ Ioc (0:ℝ) 1) (hμ : heatRead K s μ) (hν : heatRead K s ν)
    (mu : Measurable U) (mv : Measurable V') (u : p.map U = full K k s μ)
    (v : p.map V' = full K k s ν) (pair : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (ord : ∀ᵐ ω ∂p, (V' ω : Measure ℝ) ≤ (U ω : Measure ℝ)) :
    let d := fun ω => moment (variation (U ω) (V' ω)) 128
    Integrable d p ∧
    (∫ ω, d ω ∂p) = s ^ (-k) * moment (variation μ ν) (1+127*s) ∧
    (∫ ω, d ω ∂p) ≤ s ^ (-k) * Real.sqrt 128 * moment (variation μ ν) 128 := by
  let d := fun ω => moment (variation (U ω) (V' ω)) 128
  obtain ⟨i,a⟩ := output_mean hs.1 hμ mu u
  obtain ⟨j,b⟩ := output_mean hs.1 hν mv v
  have e : d =ᵐ[p] fun ω => moment (U ω) 128 - moment (V' ω) 128 :=
    ord.mono fun _ h => ordered_variation h (by norm_num)
  have ht : 1+127*s ∈ Icc (1:ℝ) 128 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have eq : (∫ ω, d ω ∂p) = s ^ (-k) * moment (variation μ ν) (1+127*s) := by
    rw [integral_congr_ae e,integral_sub i j,a,b,ordered_variation pair
      (zero_lt_one.trans_le ht.1),mul_sub]
  refine ⟨(i.sub j).congr e.symm,eq,eq.trans_le ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (wide_time ht _) (Real.rpow_nonneg hs.1.le _)

theorem height_mean [IsProbabilityMeasure p] (hs : s ∈ Ioc (0:ℝ) 1)
    (hμ : heatRead K s μ) (hν : heatRead K s ν)
    (mu : Measurable U) (mv : Measurable V') (u : p.map U = full K k s μ)
    (v : p.map V' = full K k s ν) :
    let H := fun ω => 1 + moment (U ω) 128 + moment (V' ω) 128
    Integrable H p ∧ (∫ ω, H ω ∂p) ≤
      (1 + s ^ (-k) * Real.sqrt 128) * (1 + moment μ 128 + moment ν 128) := by
  obtain ⟨i,a⟩ := output_mean hs.1 hμ mu u
  obtain ⟨j,b⟩ := output_mean hs.1 hν mv v
  have ix : Integrable (fun ω => 1 + moment (U ω) 128) p := (integrable_const _).add i
  refine ⟨ix.add j,?_⟩
  rw [integral_add ix j,integral_add (integrable_const _) i,integral_const,
    probReal_univ,one_smul,a,b]
  have ht : 1+127*s ∈ Icc (1:ℝ) 128 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have m := Real.rpow_nonneg hs.1.le (-k)
  linarith [mul_le_mul_of_nonneg_left (wide_time ht μ) m,
    mul_le_mul_of_nonneg_left (wide_time ht ν) m,
    mul_nonneg m (Real.sqrt_nonneg 128),tail_nonneg μ 128,tail_nonneg ν 128]

end Unified.Local17.Physical

#check Unified.Local17.Physical.variation_add_of_order
#print axioms Unified.Local17.Physical.variation_add_of_order
#check Unified.Local17.Physical.ordered_variation
#print axioms Unified.Local17.Physical.ordered_variation
#check Unified.Local17.Physical.output_mean
#print axioms Unified.Local17.Physical.output_mean
#check Unified.Local17.Physical.distance_mean
#print axioms Unified.Local17.Physical.distance_mean
#check Unified.Local17.Physical.height_mean
#print axioms Unified.Local17.Physical.height_mean
