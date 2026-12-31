import Unified.Theory12.HeatAbsorbedProfileCore
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

variable {A : Set (ℝ → ℝ)}

theorem identity_cont (hI : IsCompact I) (b : ℝ →ᵇ ℝ) :
    Tendsto (fun s => ∫ x in I, |heat s b x-b x|) (𝓝[>] 0) (𝓝 0) := by
  have l : Tendsto (fun s => ∫ x in I, |Mild.heat b s x-b x|) (𝓝 0) (𝓝 0) := by
    nth_rw 2 [← integral_zero (μ:=volume.restrict I) (G:=ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖b‖+‖b‖)
      (Eventually.of_forall fun s => (((Mild.heat_cont b).comp
        (continuous_const.prodMk continuous_id)).sub b.continuous).abs.aestronglyMeasurable)
      ?_ (integrableOn_const hI.measure_lt_top.ne) ?_
    · refine Eventually.of_forall fun s => ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add (Mild.heat_bound b s x) (b.norm_coe_le_norm x))
    filter_upwards with x
    have z := ((Mild.heat_cont b).comp (continuous_id.prodMk (continuous_const (y:=x)))).tendsto 0
    simpa [Function.comp_def] using (z.sub_const (b x)).abs
  refine (l.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply integral_congr_ae
  filter_upwards with x
  have e : 0 < s := hs
  rw [Terminal.heat_kernel e,heat,ite_eq_right e.ne']

theorem delta_compare (hg : Integrable g) (hu : Integrable u) (hs : 0 ≤ s) :
    (∫ x in I, |heat s g x-g x|) ≤
      (∫ x in I, |heat s u x-u x|) + 2 * ∫ x, |g x-u x| := by
  have d := (hg.sub hu).abs
  have a := (heat_int (hg.sub hu) hs).abs
  have m := ((heat_int hu hs).sub hu).abs
  have l := (integral_mono (μ:=volume.restrict I)
    ((heat_int hg hs).sub hg).abs.restrict ((m.restrict.add a.restrict).add d.restrict)
    (show ∀ x, |heat s g x-g x| ≤ (|heat s u x-u x|+|heat s (g-u) x|)+|g x-u x| from by
      intro x
      rw [← heat_sub hg hu hs]
      calc
        _ ≤ |heat s g x-heat s u x|+|heat s u x-g x| := abs_sub_le _ _ _
        _ ≤ _ := by linarith [abs_sub_le (heat s u x) (u x) (g x),abs_sub_comm (u x) (g x)]))
  rw [integral_add' (m.restrict.add a.restrict) d.restrict,integral_add' m.restrict a.restrict] at l
  have la := (setIntegral_le_integral (s:=I) a (ae_of_all _ fun _ => abs_nonneg _)).trans
    (contract (hg.sub hu) hs)
  have ld := setIntegral_le_integral (s:=I) d (ae_of_all _ fun _ => abs_nonneg _)
  simp only [Pi.sub_apply] at l la ld
  linarith

theorem net (hI : IsCompact I) (hi : ∀ g ∈ A, Integrable g)
    (hc : TotallyBounded (packed A)) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ g ∈ A, (∫ x in I, |heat s g x-g x|) ≤ ε := by
  obtain ⟨D,_,hf,hcov⟩ := Metric.finite_approx_of_totallyBounded hc (ε/8) (by positivity)
  have small (a : One) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ g ∈ A,
      (∫ x, |g x-a x|) < ε/8 → (∫ x in I, |heat s g x-g x|) ≤ ε := by
    have ia := memLp_one_iff_integrable.mp (Lp.memLp a)
    obtain ⟨b,hb,bi⟩ := ia.exists_boundedContinuous_integral_sub_le
      (show 0 < ε/8 by positivity)
    simp only [Real.norm_eq_abs] at hb
    filter_upwards [self_mem_nhdsWithin,((identity_cont hI b).eventually
      (gt_mem_nhds (show 0 < ε/2 by positivity)))] with s hs ht
    intro g hg e
    have j := hi g hg
    have q := integral_mono (j.sub bi).abs ((j.sub ia).abs.add (ia.sub bi).abs)
      (fun x => abs_sub_le (g x) (a x) (b x))
    rw [integral_add' (j.sub ia).abs (ia.sub bi).abs] at q
    simp only [Pi.sub_apply] at q
    exact (delta_compare j bi (show 0 ≤ s from (show 0 < s from hs).le)).trans (by linarith)
  filter_upwards [(eventually_all_finite hf).mpr fun a _ => small a] with s h
  intro g hg
  let b := (hi g hg).toL1 g
  obtain ⟨a,ha,he'⟩ := mem_iUnion₂.mp (hcov (show b ∈ packed A from
    ⟨g,hg,(hi g hg).coeFn_toL1⟩))
  apply h a ha g hg
  rw [Metric.mem_ball,one_dist] at he'
  exact lt_of_eq_of_lt (integral_congr_ae (by
    filter_upwards [(hi g hg).coeFn_toL1] with x hx
    rw [show b x = g x from hx])) he'

end HAP
end Unified.Theory12
