import Unified.ResolveTransportMean

/-! Reversal of time integration in the transport identity.
The uniform majorant is required only on a strip of width one. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Unified.Resolve.Transport

variable {F G : ℝ → ℝ → ℝ} {T l r h : ℝ} {H : ℝ → ℝ}

theorem band_int (hl : 0 < l) (hh : h ≤ 1)
    (hg : Measurable (Function.uncurry G)) (hi : Integrable H (dt (T+1)))
    (hM : ∀ᵐ v ∂dt (T+1), ∀ y ∈ Icc r (r+1), |G v y| ≤ H v) :
    Integrable (band G l r h) ((dt T).prod (dt (T+1))) := by
  apply (hi.comp_snd (dt T)).mono' (band_meas hg l r h).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))),
    Measure.quasiMeasurePreserving_snd.ae hM] with z hz hm
  unfold band
  by_cases hv : z.2 ∈ Ioc z.1 (z.1+h)
  · rw [indicator_of_mem hv,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) hz.1.le))).trans ?_
    exact hm _ ⟨by linarith [hv.2],by linarith [hv.1]⟩
  rw [indicator_of_notMem hv,norm_zero]
  exact (abs_nonneg _).trans (hm r ⟨le_rfl,by linarith⟩)

theorem integral_average (hl : 0 < l) (hr : 0 < r)
    (hg : Measurable (Function.uncurry G))
    (hgc : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ContinuousOn (G s) (Ioi 0))
    (hi : Integrable H (dt (T+1)))
    (hM : ∀ᵐ v ∂dt (T+1), ∀ y ∈ Icc r (r+1), |G v y| ≤ H v) :
    Tendsto (fun h => ∫ v, average G T l r h v ∂dt (T+1)) (𝓝[>] 0)
      (𝓝 (∫ v, Real.exp (-l*v) * G v r ∂dt T)) := by
  have he : (∫ v, (Ioc 0 T).indicator (fun v => Real.exp (-l*v)*G v r) v ∂dt (T+1)) =
      ∫ v, Real.exp (-l*v) * G v r ∂dt T := by
    unfold dt
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right
      (Ioc_subset_Ioc_right (show T ≤ T+1 by linarith))]
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence H _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hgc] with v hv hc
    exact average_limit hg hr hv.1 hc T l
  · filter_upwards with h
    exact (((band_meas hg l r h).stronglyMeasurable.integral_prod_left'
      (μ:=dt T)).measurable.div_const h).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hp hh
    filter_upwards [hM] with v hv
    exact average_bound hl hp hh.le hv T

theorem weight_int (hl : 0 < l)
    (hm : ∀ r > 0, Measurable (fun s => F s r))
    (hb : ∀ s ≥ 0, ∀ r > 0, |F s r| ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hr : 0 < r) :
    IntegrableOn (fun s => Real.exp (-l*s) * F (s+h) r) (Ioc a b) := by
  apply Integrable.of_bound ((measurable_const.mul measurable_id).exp.mul
    ((hm r hr).comp (measurable_id.add_const h))).aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' := ha.trans hs.1.le
  change ‖Real.exp (-l*s)*F (s+h) r‖ ≤ 1
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) hs'))).trans
      (hb _ (add_nonneg hs' hh) r hr)

theorem average_identity (hl : 0 < l) (hr : 0 < r) (hp : 0 < h) (hh : h ≤ 1)
    (hm : ∀ r > 0, Measurable (fun s => F s r))
    (hb : ∀ s ≥ 0, ∀ r > 0, |F s r| ≤ 1)
    (hg : Measurable (Function.uncurry G)) (hi : Integrable H (dt (T+1)))
    (hM : ∀ᵐ v ∂dt (T+1), ∀ y ∈ Icc r (r+1), |G v y| ≤ H v)
    (he : ∀ s ≥ 0, ∀ h ≥ 0, ∀ r > 0, F (s+h) r = F s (r+h) +
      ∫ v in Ioc s (s+h), G v (s+h+r-v)) :
    (∫ v, average G T l r h v ∂dt (T+1)) = ((∫ s, Real.exp (-l*s)*F (s+h) r ∂dt T) -
      (∫ s, Real.exp (-l*s)*F s (r+h) ∂dt T)) / h := by
  have hI := band_int hl hh hg hi hM
  have hf : Integrable (fun s => Real.exp (-l*s)*F s (r+h)) (dt T) := by
    simpa [IntegrableOn,dt] using weight_int hl hm hb (b:=T) le_rfl
      (le_refl (0:ℝ)) (add_pos hr hp)
  unfold average
  rw [integral_div,← integral_prod_symm _ hI,integral_prod _ hI,
    ← integral_sub (weight_int hl hm hb le_rfl hp.le hr) hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsub : Ioc s (s+h) ⊆ Ioc 0 (T+1) := Ioc_subset_Ioc hs.1.le (add_le_add hs.2 hh)
  simp only [band,dt]
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hsub,
    integral_const_mul,he s hs.1.le h hp.le r hr]
  ring

end Unified.Resolve.Transport
