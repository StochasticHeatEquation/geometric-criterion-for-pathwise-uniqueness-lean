import Unified.Local16.LogMartingale
import Unified.TailJumpLocal

/-! The finite relative clock is continuous even at the endpoint.
Subtracting its drift therefore preserves the entire log jump process. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem cum_continuous {T : ℝ≥0} {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f)
    (hfin : cum f T < ∞) :
    Continuous (fun t => (cum f (min t T)).toReal) := by
  let g := fun y : ℝ => f y.toNNReal
  let K := fun x => ∫ y in (0:ℝ)..x, (g y).toReal
  have hg : Measurable g := hf.comp measurable_real_toNNReal
  have hl (r : ℝ≥0) : cum f r = ∫⁻ y in Ioc 0 (r:ℝ), g y := time_change hf 0 r
  have hb (r : ℝ≥0) (hr : r ≤ T) : (∫⁻ y in Ioc 0 (r:ℝ), g y) < ∞ :=
    (hl r).symm.trans_lt ((cum_mono f hr).trans_lt hfin)
  have hi : IntervalIntegrable (fun y => (g y).toReal) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
      (integrable_toReal_of_lintegral_ne_top hg.aemeasurable (hb T le_rfl).ne)
  have hK : AbsolutelyContinuousOnInterval K 0 T :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hm : Continuous (fun r => ((min r T : ℝ≥0) : ℝ)) := by fun_prop
  refine (hK.continuousOn.comp_continuous hm (fun r => ?_)).congr ?_
  · rw [uIcc_of_le T.coe_nonneg]
    exact ⟨(min r T).coe_nonneg,NNReal.coe_le_coe.mpr (min_le_right ..)⟩
  · intro r
    simp only [Function.comp_apply,K]
    rw [hl,intervalIntegral.integral_of_le (min r T).coe_nonneg,
      integral_toReal hg.aemeasurable (ae_lt_top hg (hb _ (min_le_right ..)).ne)]

theorem log_cadlag {T : ℝ≥0} {Z : ℝ≥0 → ℝ} {b : ℝ}
    (hc : IsCadlag Z) (hb : 0 < b) (hl : ∀ t ≤ T, b ≤ Z t) :
    IsCadlag (fun t => log (Z (min t T))) := by
  have hg : Continuous (fun x => log (max b x)) :=
    (continuous_const.max continuous_id).log (fun x => (hb.trans_le (le_max_left b x)).ne')
  have h := (Unified.Tail.cadlag_min hc T).continuous_comp hg
  have he : (fun x => log (max b x)) ∘ (fun t => Z (min T t)) =
      fun t => log (Z (min t T)) := by
    funext r
    rw [Function.comp_apply,max_eq_right (hl _ (min_le_left ..)),min_comm]
  rwa [he] at h

theorem drift_jumps {T : ℝ≥0} {L K : ℝ≥0 → ℝ}
    (hl : IsCadlag (fun r => L (min r T))) (hk : Continuous (fun r => K (min r T)))
    {t : ℝ≥0} (ht : 0 < t) (hT : t ≤ T) :
    let U := fun r => L (min r T) - K (min r T)
    U t - Function.leftLim U t = L t - Function.leftLim L t := by
  intro U
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hu := hl.tendsto_nhdsLT_leftLim t
  have h₁ := leftLim_eq_of_tendsto (f := L) (hu.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [min_eq_left ((le_of_lt hr).trans hT)]))
  have h₂ := leftLim_eq_of_tendsto (f := U) (hu.sub (hk.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio t))))
  rw [h₁,h₂]
  simp only [U,min_eq_left hT]
  ring

end Unified.Local16
