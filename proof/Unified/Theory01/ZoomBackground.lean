import Unified.Theory01.ZoomPlateau
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter Topology SheTheorem Unified.Gaussian
open scoped ENNReal
noncomputable section
namespace Unified.Theory01

namespace Background

/-- A measurable choice which also satisfies the smoothness and outer support
conditions of the final logarithmic tilt. -/
theorem smooth_cut (R : ℝ) (hr : 0 < R) :
    ∃ χ : ℝ → ℝ, IsTest χ ∧ Cut R χ ∧ ∀ x, 2*R ≤ |x| → χ x = 0 := by
  let χ : ContDiffBump (0:ℝ) := ⟨R,2*R,hr,by linarith⟩
  refine ⟨χ,⟨χ.contDiff,χ.hasCompactSupport⟩,
    ⟨χ.continuous.measurable,fun x => ⟨χ.nonneg,χ.le_one⟩,?_⟩,?_⟩
  · intro x hx
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact abs_le.mpr hx
  · intro x hx
    apply χ.zero_of_le_dist
    rwa [Real.dist_eq,sub_zero]

variable {R η : ℝ} {χ : ℝ → ℝ}

/-- The part of the tilted measure left after removing the prescribed masses. -/
def residual (ξ : FiniteMeasure ℝ) (he : η ∈ Ioo (0:ℝ) 1) (hc : Cut R χ) :
    FiniteMeasure ℝ := by
  refine ⟨ξ.toMeasure.withDensity (fun x => ENNReal.ofReal (weight η χ x)),
    isFiniteMeasure_of_le ξ.toMeasure ?_⟩
  have m : (fun x => ENNReal.ofReal (weight η χ x)) ≤ᵐ[ξ.toMeasure] 1 :=
    ae_of_all _ fun x => (ENNReal.ofReal_le_ofReal (weight_bounds he hc x).2).trans_eq
      ENNReal.ofReal_one
  exact (withDensity_mono m).trans_eq withDensity_one

theorem small_pair (ξ : FiniteMeasure ℝ) (he : η ∈ Ioo (0:ℝ) 1) (hc : Cut R χ)
    {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ}
    (h : ∀ x, weight η χ x * |f x| ≤ δ * heatKernel 32 x) :
    Integrable f (residual ξ he hc).toMeasure ∧
    pair (residual ξ he hc) (fun x => |f x|) ≤ δ * pair ξ (heatKernel 32) := by
  have hw : Measurable (weight η χ) :=
    measurable_const.sub (measurable_const.mul hc.meas)
  have hn (x) : 0 ≤ weight η χ x := he.1.le.trans (weight_bounds he hc x).1
  have hi : Integrable (fun x => δ * heatKernel 32 x) ξ.toMeasure := by
    apply Integrable.const_mul
    have ht : (0:ℝ) < 32 := by norm_num
    exact (integrable_const (μ:=ξ.toMeasure) (heatKernel 32 0)).mono'
      (continuous_heatKernel ht).measurable.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        exact heatKernel_le_at_zero ht x)
  have hwf : Integrable (fun x => weight η χ x * |f x|) ξ.toMeasure := by
    apply hi.mono' (hw.mul hf.abs.measurable).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖weight η χ x * |f x|‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (hn x) (abs_nonneg (f x)))]
      exact h x
  have fin : ∀ᵐ x ∂ξ.toMeasure, ENNReal.ofReal (weight η χ x) < ∞ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  constructor
  · apply (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal fin).mpr
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)]
    apply hi.mono' (hw.mul hf.measurable).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖weight η χ x * f x‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn x)]
      exact h x
  · change (∫ x, |f x| ∂ξ.toMeasure.withDensity (fun x => ENNReal.ofReal (weight η χ x))) ≤ _
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal fin]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)]
    exact (integral_mono hwf hi h).trans_eq (integral_const_mul _ _)

end Background

open Background

/-- One radius and one strictly positive floor work for every free-segment
state obeying the heat budget and every measurable plateau. No bound on the
total masses is used. -/
theorem zoom_background_small {ι : Type*} [Finite ι] {b M₂ : ℝ}
    (hb : 0 < b) (hu : b < 1/16) (hm : 0 < M₂)
    (f : ι → ℝ → ℝ) (hf : ∀ i, ZoomPhysical b (f i))
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ R : ℝ, 0 < R ∧ ∃ η : ℝ, ∃ he : η ∈ Ioo (0:ℝ) 1,
      ∀ (χ : ℝ → ℝ) (hc : Cut R χ) (ξ : FiniteMeasure ℝ),
      pair ξ (heatKernel 32) ≤ M₂ → ∀ i,
        Integrable (f i) (residual ξ he hc).toMeasure ∧
        pair (residual ξ he hc) (fun x => |f i x|) < ε i / 4 ∧
        |pair (residual ξ he hc) (f i)| < ε i / 4 := by
  let δ := fun i => ε i / (8*M₂)
  have hd (i) : 0 < δ i := div_pos (hε i) (by positivity)
  obtain ⟨R,hR,H⟩ := domination hb hu hf hd
  have pos : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,huη,hχ⟩ := (pos.and H).exists
  refine ⟨R,hR,η,⟨hη,huη⟩,?_⟩
  intro χ hc ξ hξ i
  obtain ⟨hi,hp⟩ := small_pair ξ ⟨hη,huη⟩ hc ((hf i).ratio hb hu).1 (hχ χ hc i)
  have eq : δ i * M₂ = ε i / 8 := by unfold δ; field_simp
  have lt := (hp.trans (mul_le_mul_of_nonneg_left hξ (hd i).le)).trans_lt
    (show δ i * M₂ < ε i / 4 by rw [eq]; linarith [hε i])
  exact ⟨hi,lt,abs_integral_le_integral_abs.trans_lt lt⟩

end Unified.Theory01
