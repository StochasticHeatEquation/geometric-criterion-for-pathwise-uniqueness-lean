import Unified.ResolveTransportBand

/-! A right derivative in remaining heat time, obtained from transport without
requiring differentiability of the time marginals or their source. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Unified.Resolve

namespace Transport

theorem shift_integral {w : ℝ → ℝ} {T h : ℝ} (hT : 0 < T) (hp : 0 < h)
    (hi : ∀ a ≥ 0, ∀ b, IntegrableOn w (Ioc a b)) :
    (∫ s, w (s+h) ∂dt T) =
      (∫ s, w s ∂dt T) + (∫ s in Ioc T (T+h), w s) - (∫ s in Ioc 0 h, w s) := by
  have hI : ∀ a ≥ 0, ∀ b ≥ a, IntervalIntegrable w volume a b :=
    fun a ha b hb => (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hi a ha b)
  have h₁ : T ≤ T+h := le_add_of_nonneg_right hp.le
  have h₂ : h ≤ T+h := le_add_of_nonneg_left hT.le
  unfold dt
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_comp_add_right,
    zero_add, ← intervalIntegral.integral_of_le hT.le,
    ← intervalIntegral.integral_of_le h₁, ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_add_adjacent_intervals (hI _ le_rfl _ hT.le) (hI _ hT.le _ h₁),
    ← intervalIntegral.integral_add_adjacent_intervals (hI _ le_rfl _ hp.le) (hI _ hp.le _ h₂),
    add_sub_cancel_left]

theorem shifted_limit {F : ℝ → ℝ → ℝ} {T l r : ℝ} (hT : 0 < T) (hl : 0 < l)
    (hm : ∀ r > 0, Measurable (fun s => F s r))
    (hb : ∀ s ≥ 0, ∀ r > 0, |F s r| ≤ 1)
    (hc : ∀ s ≥ 0, ∀ r > 0, ContinuousWithinAt (fun t => F t r) (Ici s) s)
    (hr : 0 < r) :
    Tendsto (fun h => ((∫ s, Real.exp (-l*s)*F (s+h) r ∂dt T) -
      (∫ s, Real.exp (-l*s)*F s r ∂dt T)) / h) (𝓝[>] 0)
      (𝓝 (Real.exp (-l*T)*F T r - F 0 r + l*(∫ s, Real.exp (-l*s)*F s r ∂dt T))) := by
  let w := fun s => Real.exp (-l*s)*F s r
  have hw : Measurable w := (measurable_const.mul measurable_id).exp.mul (hm r hr)
  have hi : ∀ a ≥ 0, ∀ b, IntegrableOn w (Ioc a b) := by
    intro a ha b
    simpa [w] using weight_int hl hm hb (b:=b) ha (le_refl 0) hr
  have hwc : ∀ a ≥ 0, ContinuousWithinAt w (Ici a) a :=
    fun a ha => ContinuousWithinAt.mul (by fun_prop) (hc a ha r hr)
  have hd : HasDerivWithinAt (fun h => Real.exp (l*h)) l (Ici (0:ℝ)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul l).exp.hasDerivWithinAt (s:=Ici 0))
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_singleton] at hd
  have he : Tendsto (fun h => Real.exp (l*h)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using ((show Continuous (fun h => Real.exp (l*h)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have ht := (he.mul ((right_mean hw (hwc T hT.le)).sub (right_mean hw (hwc 0 le_rfl)))).add
    (hd.mul_const (∫ s, w s ∂dt T))
  rw [one_mul,show w 0 = F 0 r by simp [w]] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  have hp' : 0 < h := hp
  have hu : (∫ s, Real.exp (-l*s)*F (s+h) r ∂dt T) =
      Real.exp (l*h) * (∫ s, w (s+h) ∂dt T) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    unfold w
    rw [← mul_assoc,← Real.exp_add,show l*h + -l*(s+h) = -l*s by ring]
  rw [hu,shift_integral hT hp' hi,zero_add]
  change _ = (_ - (∫ s, w s ∂dt T)) / h
  rw [slope_def_field,mul_zero,Real.exp_zero,sub_zero]
  ring

end Transport
open Transport

theorem transport (F G : ℝ → ℝ → ℝ) {T l : ℝ} (hT : 0 < T) (hl : 0 < l)
    (hm : ∀ r > 0, Measurable (fun s => F s r))
    (hb : ∀ s ≥ 0, ∀ r > 0, |F s r| ≤ 1)
    (hc : ∀ s ≥ 0, ∀ r > 0, ContinuousWithinAt (fun t => F t r) (Ici s) s)
    (hg : Measurable (Function.uncurry G))
    (hgc : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ContinuousOn (G s) (Ioi 0))
    (hd : ∀ U > 0, ∀ a > 0, ∀ b > a, ∃ H : ℝ → ℝ, IntegrableOn H (Ioc 0 U) ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 U), ∀ r ∈ Icc a b, |G s r| ≤ H s)
    (he : ∀ s ≥ 0, ∀ h ≥ 0, ∀ r > 0, F (s+h) r = F s (r+h) +
      ∫ v in Ioc s (s+h), G v (s+h+r-v))
    (r : ℝ) (hr : 0 < r) :
    HasDerivWithinAt (fun y => ∫ s in Ioc (0:ℝ) T, Real.exp (-l*s) * F s y)
      (Real.exp (-l*T)*F T r - F 0 r + l*(∫ s in Ioc (0:ℝ) T, Real.exp (-l*s)*F s r)
        - ∫ s in Ioc (0:ℝ) T, Real.exp (-l*s)*G s r) (Ici r) r := by
  obtain ⟨H,hi,hM⟩ := hd (T+1) (by linarith) r hr (r+1) (by linarith)
  have ht := (shifted_limit hT hl hm hb hc hr).sub (integral_average hl hr hg hgc hi hM)
  have hu : Tendsto (fun y => y-r) (𝓝[>] r) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] r ≤ 𝓝 r)).sub_const r
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact sub_pos.mpr (show r < y from hy)
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_singleton]
  apply (ht.comp hu).congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (gt_mem_nhds (show r < r+1 by linarith))] with y hy hy'
  have h₁ : 0 < y-r := sub_pos.mpr hy
  have h₂ : y-r ≤ 1 := by linarith
  simp only [Function.comp_apply,slope_def_field,average_identity hl hr h₁ h₂ hm hb hg hi hM he,
    show r+(y-r) = y by ring,dt]
  ring

end Unified.Resolve
