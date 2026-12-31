import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Unified.Local16.Predictable

/-! Absolutely continuous exponential of a possibly unbounded but
integrable clock rate. Time in the jump equation is nonnegative real. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem exp_primitive {f : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (c : ℝ) :
    let U := fun x => Real.exp (c * ∫ r in (0:ℝ)..x, f r)
    IntegrableOn (fun x => U x * (c * f x)) (Ioc s t) ∧
    (∫ x in Ioc s t, U x * (c * f x)) = U t - U s := by
  intro U
  let K := fun x => ∫ r in (0:ℝ)..x, f r
  have hK : AbsolutelyContinuousOnInterval K 0 t :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hsub : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst,uIcc_of_le (hs.trans hst)]
    exact Icc_subset_Icc_left hs
  let E := fun y : ℝ => Real.exp (c*y)
  have he : ContDiff ℝ 1 E := by unfold E; fun_prop
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hK.continuousOn)
    he.locallyLipschitz.locallyLipschitzOn
  have hu : AbsolutelyContinuousOnInterval U s t :=
    (hC.comp_absolutelyContinuousOnInterval (mapsTo_image K _) hK).mono hsub
  have hd : (fun x => U x * (c*f x)) =ᵐ[volume.restrict (Ioc s t)] deriv U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hf.ae_hasDerivAt_integral]
      with x hx h
    have hx' : x ∈ uIcc s t := by rw [uIcc_of_le hst]; exact Ioc_subset_Icc_self hx
    exact ((h (hsub hx') 0 (by simp)).const_mul c).exp.deriv.symm
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
    hu.intervalIntegrable_deriv).congr hd.symm,?_⟩
  rw [integral_congr_ae hd,← intervalIntegral.integral_of_le hst,hu.integral_deriv_eq_sub]

theorem time_change {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (s t : ℝ≥0) :
    (∫⁻ r in Ioc s t, f r ∂timeMeasure) = ∫⁻ r in Ioc (s:ℝ) t, f r.toNNReal ∂volume := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hp : NNReal.toReal ⁻¹' Ioc (s:ℝ) t = Ioc s t := by ext; simp
  have h := setLIntegral_map (μ := timeMeasure) (g := NNReal.toReal)
    (s := Ioc (s:ℝ) t) measurableSet_Ioc
    (show Measurable (fun r : ℝ => f r.toNNReal) from hf.comp measurable_real_toNNReal)
    he.measurable
  have hsub : Ioc (s:ℝ) t ⊆ Ici (0:ℝ) := fun _ h => s.coe_nonneg.trans h.1.le
  rw [timeMeasure,he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub,hp] at h
  simpa only [Real.toNNReal_coe] using h.symm

end Unified.Local16
