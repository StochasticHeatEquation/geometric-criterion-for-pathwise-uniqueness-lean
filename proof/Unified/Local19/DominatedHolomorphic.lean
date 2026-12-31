import Unified.Local19.Disc
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Local analytic dependence of a half-line integral. Cauchy bounds
on smaller balls give an integrable majorant for the parameter derivative.
The derivative is measurable as a limit of measurable difference quotients. -/

noncomputable section
open Metric Filter MeasureTheory
open scoped Topology

namespace Unified.Local19

variable {U : Set ℂ} {F : ℂ → ℝ → ℂ} {B : ℝ → ℝ}

theorem dominated_analytic (ho : IsOpen U)
    (hF : ∀ s : ℝ, 0 < s → AnalyticOnNhd ℂ (fun z => F z s) U)
    (hm : ∀ z ∈ U, ContinuousOn (F z) (Set.Ioi 0))
    (hb : ∀ z ∈ U, ∀ s : ℝ, 0 < s → ‖F z s‖ ≤ B s)
    (hi : IntegrableOn B (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (fun z => ∫ s in Set.Ioi (0:ℝ), F z s) U := by
  intro c hc
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [ho.mem_nhds hc] with z hz
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  let D := fun w s => deriv (fun y => F y s) w
  have hs : ∀ᵐ s ∂μ, 0 < s := ae_restrict_mem measurableSet_Ioi
  have hme (w : ℂ) (hw : w ∈ U) : AEStronglyMeasurable (F w) μ :=
    (hm w hw).aestronglyMeasurable measurableSet_Ioi
  have hD : AEStronglyMeasurable (D z) μ := by
    classical
    let G := fun (y : ℂ) (s : ℝ) => if y ∈ U then
      (y-z)⁻¹ • (F y s - F z s) else (0:ℂ)
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := G) ?_ ?_
    · intro y
      by_cases hy : y ∈ U
      · simp only [G, ite_eq_left hy]
        exact ((hme y hy).sub (hme z hz)).const_smul ((y-z)⁻¹ : ℂ)
      · simp only [G, ite_eq_right hy]
        exact aestronglyMeasurable_const
    · filter_upwards [hs] with s h
      refine (hF s h z hz).differentiableAt.hasDerivAt.tendsto_slope.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with y hy
      simp only [G, ite_eq_left hy, slope_def_module]
  have hsub : ball z (r/2) ⊆ U := (ball_subset_ball (by linarith : r/2 ≤ r)).trans hrU
  have hbound : ∀ᵐ s ∂μ, ∀ y ∈ ball z (r/2), ‖D y s‖ ≤ B s / (r/2) := by
    filter_upwards [hs] with s h
    intro y hy
    have hsmall : ball y (r/2) ⊆ U := (ball_half_subset y hy).trans hrU
    have hcau := cauchy_openDisc (F := fun w => F w s) (c := y) (b := r/2)
      (by positivity) (fun w hw => hF s h w (hsmall hw))
      (fun w hw => hb w (hsmall hw) s h) 1
    simpa [D] using hcau
  have hdi : ∀ᵐ s ∂μ, ∀ y ∈ ball z (r/2), HasDerivAt (F · s) (D y s) y := by
    filter_upwards [hs] with s h
    exact fun y hy => (hF s h y (hsub hy)).differentiableAt.hasDerivAt
  have hint : Integrable (F z) μ := Integrable.mono' hi (hme z hz) (hs.mono (hb z hz))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := μ) (bound := fun s => B s / (r/2))
    (ball_mem_nhds z (by positivity : 0 < r/2))
    (Filter.eventually_of_mem (ho.mem_nhds hz) hme) hint hD hbound (Integrable.div_const hi _) hdi).2.differentiableAt

end Unified.Local19
