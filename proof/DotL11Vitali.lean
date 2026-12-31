import DotStopRank
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {Y : Ω → ℝ} {Z : ℕ → Ω → ℝ}
set_option maxHeartbeats 1200000

/-- The first moment of the error is a conclusion, including integrability of the limit. -/
theorem vitali_error (hui : UniformIntegrable Z 1 P)
    (hp : TendstoInMeasure P Z atTop Y) :
    (∀ j, Integrable (fun ω => Y ω - Z j ω) P) ∧
    Tendsto (fun j => ∫ ω, |Y ω - Z j ω| ∂P) atTop (𝓝 0) := by
  have hy := hui.integrable_of_tendstoInMeasure hp
  have hz (j) := memLp_one_iff_integrable.mp (hui.memLp one_ne_zero j)
  have hl := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    (fun j => (hz j).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hy)
    hui.unifIntegrable hp
  refine ⟨fun j => hy.sub (hz j),?_⟩
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  change (eLpNorm (Z j - Y) 1 P).toReal = ∫ ω, |Y ω - Z j ω| ∂P
  have hi := (hz j).sub hy
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  have he : (∫⁻ ω, ‖(Z j - Y) ω‖ₑ ∂P) =
      ENNReal.ofReal (∫ ω, |Y ω - Z j ω| ∂P) := by
    have hd : Integrable (fun ω => Y ω - Z j ω) P := hy.sub (hz j)
    rw [ofReal_integral_eq_lintegral_ofReal hd.abs
      (ae_of_all _ fun _ => abs_nonneg _)]
    apply lintegral_congr
    intro ω
    rw [Pi.sub_apply,Real.eNorm_eq_ofReal_abs,abs_sub_comm]
  rw [he,ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]

theorem closed_probability (h : ∀ j, Increment F P s t (Z j))
    (hui : UniformIntegrable Z 1 P) (hp : TendstoInMeasure P Z atTop Y) :
    ClosedIncrement F P s t Y :=
  closed_l1 h (vitali_error hui hp).1 (vitali_error hui hp).2

/-- A second-moment bound on the martingale sums, not on the uncentered state. -/
theorem uniform_of_second (hm : ∀ j, AEStronglyMeasurable (Z j) P)
    {C : ℝ≥0∞} (hc : C ≠ ∞) (h : ∀ j, eLpNorm (Z j) 2 P ≤ C) :
    UniformIntegrable Z 1 P := by
  let p : ℝ := 1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal
  have hpos : 0 < p := by norm_num [p]
  have upper (j : ℕ) (A : Set Ω) :
      eLpNorm (Z j) 1 (P.restrict A) ≤ C * P A ^ p := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p:=1) (q:=2) (by norm_num)
      (hm j).restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    have hb : eLpNorm (Z j) 2 (P.restrict A) ≤ C :=
      (eLpNorm_mono_measure (Z j) Measure.restrict_le_self).trans (h j)
    exact mul_le_mul_left hb _
  refine ⟨?_,lt_of_le_of_lt (iSup_le fun j => ?_) (lt_top_iff_ne_top.mpr hc)⟩
  · have ht : Tendsto (fun x : ℝ≥0∞ => C * x ^ p) (𝓝 0) (𝓝 0) := by
      have hh := ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_rpow_const (y:=p)).tendsto (0:ℝ≥0∞)) (Or.inr hc)
      simpa only [ENNReal.zero_rpow_of_pos hpos,mul_zero] using hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun x => iSup_le fun j => iSup_le fun A =>
        iSup_le fun hA => (upper j A).trans
          (mul_le_mul_right (ENNReal.rpow_le_rpow hA hpos.le) _)
  · simpa using upper j univ

theorem closed_second (h : ∀ j, Increment F P s t (Z j))
    {C : ℝ≥0∞} (hc : C ≠ ∞) (h2 : ∀ j, eLpNorm (Z j) 2 P ≤ C)
    (hp : TendstoInMeasure P Z atTop Y) :
    ClosedIncrement F P s t Y :=
  closed_probability h
    (uniform_of_second (fun j => (h j).2.1.aestronglyMeasurable) hc h2) hp

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
