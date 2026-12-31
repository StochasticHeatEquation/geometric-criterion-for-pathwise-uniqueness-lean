import Unified.Local16.FreeEvolve
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {k γ q C b t R M : ℝ}
  {f g : ℝ → ℝ}
variable {U : ℝ → Ω → ℝ≥0} {a c D E : ℝ}

theorem FreeDensity.center (h : FreeDensity P X μ T k γ q C U)
    (ht : (T:ℝ) ∈ Icc (1/2:ℝ) 1) (hk : 0 ≤ k) (hγ : 0 ≤ γ ∧ γ < 1)
    (hq : 1 < q) (hf : Bright f) (hb : 0 < b) (hM : 0 < M)
    (hu : ∀ x ∈ tsupport f, HeatStart.evolve μ T x ≤ b*M)
    (hD : 0 ≤ D) (hd : ∀ x, ‖f x‖ ≤ D) :
    eLpNorm (fun w => pair (X T w) f - freeMean μ T f) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((D * (|C| * (1+b^γ)) * volume.real (tsupport f)) * (1+M^γ)) := by
  have hp : 0 < (T:ℝ) := by linarith [ht.1]
  let V := fun x w => f x * ((U x w : ℝ) - HeatStart.evolve μ T x)
  have hm := hf.test.1.continuous.measurable
  have hh : Measurable (HeatStart.evolve μ T) := (show Continuous (HeatStart.evolve μ T) from
    continuous_iff_continuousAt.mpr fun x =>
      (HeatStart.joint_continuous μ hp x).comp (f:=fun y => ((T:ℝ),y))
        (continuous_const.prodMk continuous_id).continuousAt).measurable
  have hv : Measurable (Function.uncurry V) := (hm.comp measurable_fst).mul
    ((NNReal.continuous_coe.measurable.comp h.measurable).sub (hh.comp measurable_fst))
  have hs : IsCompact (tsupport f) := hf.test.2
  have hi : IsFiniteMeasure (volume.restrict (tsupport f)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  have he : (fun w => pair (X T w) f - freeMean μ T f) =ᵐ[P]
      fun w => ∫ x in tsupport f, V x w := by
    filter_upwards [h.pair_eq f,(h.pair_mean hp hm hf.nonneg hd).2.2] with w hw hw'
    rw [hw,freeMean,← integral_sub hw' (free_product μ hp hm hd)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [V,image_eq_zero_of_notMem_tsupport hx])]
    simp only [V,mul_sub]
  let K := |C| * (1+b^γ) * (1+M^γ)
  refine (free_integral_norm _ hq hv he (B := ENNReal.ofReal D * ENNReal.ofReal K) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    change eLpNorm (f x • (fun w => (U x w : ℝ) - HeatStart.evolve μ T x)) _ _ ≤ _
    rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hd x)) ((h.moment x).trans
      (ENNReal.ofReal_le_ofReal (free_growth ht hk hγ hb hM (HeatStart.nonneg _ _ _) (hu x hx) C)))
  · rw [Measure.restrict_apply_univ,← ENNReal.ofReal_mul hD]
    have hx : volume (tsupport f) = ENNReal.ofReal (volume.real (tsupport f)) :=
      (ENNReal.ofReal_toReal hs.measure_lt_top.ne).symm
    rw [hx,← ENNReal.ofReal_mul (by unfold K; positivity)]
    unfold K
    congr 1
    ring

end Unified.Local16.Control
