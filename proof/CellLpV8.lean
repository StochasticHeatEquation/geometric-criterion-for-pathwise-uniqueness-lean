import Unified.Theory12.Free
import KilledCellV8
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open MeasureTheory Filter Real Topology SheTheorem
open scoped ENNReal
namespace Unified.Theory12.V8Cell

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ι → Ω → ℝ} {l : Filter ι}

theorem l1_of_abs (hi : ∀ᶠ i in l, Integrable (f i) μ)
    (hl : Tendsto (fun i => ∫ x, |f i x| ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) 1 μ) l (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hl
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards [hi] with i hi
  simp only [Function.comp_apply,eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,Real.norm_eq_abs]

theorem l2_of_square (hi : ∀ᶠ i in l, MemLp (f i) 2 μ)
    (hl : Tendsto (fun i => ∫ x, (f i x)^2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hl
  rw [ENNReal.ofReal_zero] at h
  have hr := (ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto.comp h
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hr
  apply hr.congr'
  filter_upwards [hi] with i hi
  have h2 := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  have he := ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => sq_nonneg _)
  simp only [Function.comp_apply,he,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num) hi.aestronglyMeasurable,show (2:ℝ≥0∞).toReal = 2 by norm_num,
    ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem free_eLpNorm_one {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun l => eLpNorm (fun x => free l t x y - heatKernel t (x-y)) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
  refine l1_of_abs ?_ (free_real_L1 ht y)
  filter_upwards [mesh_pos] with l hl
  exact (free_integrable_real hl ht y).sub (heat_integrable ht y)

theorem killed_eLpNorm_one (rev : Bool) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun n => eLpNorm (fun x => oriented rev n t x y - heatKernel t (x-y)) 1 volume)
      atTop (𝓝 0) := by
  obtain ⟨hb,_,h1,_⟩ := killed_cell_heat_convergence (T:=1) rev y ht
  refine l1_of_abs ?_ h1
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (hb n hn).2.1.sub (heat_integrable ht y)

theorem killed_eLpNorm_two (rev : Bool) (T y : ℝ) :
    Tendsto (fun n => eLpNorm (fun p : ℝ × ℝ =>
      oriented rev n p.1 p.2 y - heatKernel p.1 (p.2-y)) 2
      ((volume.restrict (Set.Ioo 0 T)).prod volume)) atTop (𝓝 0) := by
  obtain ⟨_,_,_,h2⟩ := killed_cell_heat_convergence (T:=T) rev y (t:=1) zero_lt_one
  refine l2_of_square ?_ h2
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  obtain ⟨hk,hp⟩ := killed_cell_mem_two rev T y hn
  exact hk.sub hp

end Unified.Theory12.V8Cell
