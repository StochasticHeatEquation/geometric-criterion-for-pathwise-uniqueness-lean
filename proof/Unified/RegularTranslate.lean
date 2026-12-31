import Unified.TimeWeight
import Unified.MildKernelLimit
import Unified.Clock

open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular

open Unified.Translation

theorem heat_lip {δ L : ℝ} (hδ : 0 < δ) (_hL : δ ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc δ L, ∀ x z : ℝ,
      |heatKernel r x - heatKernel r z| ≤ C * |x-z| := by
  obtain ⟨C,hC,hb⟩ := MildKernel.bounds (show L-δ < L by linarith) 0
  refine ⟨C,hC,fun r hr x z => ?_⟩
  have h : L-r ∈ Icc 0 (L-δ) := ⟨sub_nonneg.mpr hr.2,sub_le_sub_left hr.1 L⟩
  have hd (w : ℝ) (_ : w ∈ univ) : DifferentiableAt ℝ (MildKernel.φ L 0 (L-r)) w :=
    (MildKernel.dx (sub_lt_self L (hδ.trans_le hr.1)) 0 w).differentiableAt
  have he (w : ℝ) (_ : w ∈ univ) : ‖deriv (MildKernel.φ L 0 (L-r)) w‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact (hb _ h w).2.1
  simpa only [MildKernel.φ,sub_sub_cancel,zero_sub,heatKernel_neg,Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_deriv_le hd he (mem_univ z) (mem_univ x))

private theorem shift_time {d ε a H : ℝ} (hd : 0 < d) (ha : 1 < a)
    (hH : 0 < H) (hH' : H < min 1 ((3-a)/a)) (hε : ε ∈ Ioc (0:ℝ) 1) (x z : ℝ) :
    (∫⁻ s in Ioc (0:ℝ) d, ENNReal.ofReal (spatial a (d+ε-s) x z)) ≤
    ENNReal.ofReal (timeConstant (d+1) a 0 H (Spatial.C a) * |x-z| ^ (H*a)) := by
  obtain ⟨hi,hb⟩ := weighted_strict (show 0 < d+1 by positivity) zero_lt_one ha hH hH' x z
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
  have he : 0 ≤ᵐ[volume.restrict (Ioo 0 (d+1))]
      fun s => weight 0 s * spatial a (d+1-s) x z := by
    filter_upwards with s
    exact mul_nonneg (by simp [weight]) (nonneg_spatial ..)
  rw [ofReal_integral_eq_lintegral_ofReal hi he]
  let b := fun s : ℝ => (1-ε)+s
  have hm : MeasurePreserving b volume volume := measurePreserving_add_left _ _
  have hj : MeasurableEmbedding b := (Homeomorph.addLeft (1-ε)).measurableEmbedding
  conv_rhs => rw [← hm.map_eq,hj.restrict_map,hj.lintegral_map]
  have hs : Ioc 0 d ⊆ b ⁻¹' Ioo 0 (d+1) := by
    intro s hs
    change (1-ε)+s ∈ Ioo 0 (d+1)
    exact ⟨by linarith [hs.1,hε.2],by linarith [hs.2,hε.1]⟩
  refine (lintegral_mono ?_).trans (lintegral_mono_set hs)
  intro s
  dsimp only [b]
  rw [show d+1-(1-ε+s) = d+ε-s by ring]
  exact ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_left (nonneg_spatial ..) (by simp [weight]))

private theorem space_scale {a H : ℝ} (ha : 1 < a) (d r x z : ℝ)
    (hd : 0 < d) (hr : 0 < r) :
    (∫⁻ y, ENNReal.ofReal |difference r x z y / d ^ H| ^ a) =
      ENNReal.ofReal (spatial a r x z) * (ENNReal.ofReal (d ^ (H*a)))⁻¹ := by
  have hq : 0 < d ^ (H*a) := Real.rpow_pos_of_pos hd _
  have hi : Integrable (fun y => |difference r x z y| ^ a) := (Spatial.estimate ha.le hr x z).1
  have hnn : 0 ≤ᵐ[volume] fun y => |difference r x z y| ^ a :=
    ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [spatial,ofReal_integral_eq_lintegral_ofReal hi hnn,← lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hq).ne')]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans ha).le,
    abs_div,abs_of_pos (Real.rpow_pos_of_pos hd _),Real.div_rpow (abs_nonneg _)
      (Real.rpow_nonneg hd.le _) _,← Real.rpow_mul hd.le,ENNReal.ofReal_div_of_pos hq,div_eq_mul_inv]

private theorem space_raw {D : ℝ≥0} {a H x z ε : ℝ} (ha : 1 < a)
    (hx : 0 < |x-z|) (hε : ε ∈ Ioc (0:ℝ) 1) :
    (∫⁻ p, ENNReal.ofReal |(Mild.onTime D (MildKernel.φ ((D:ℝ)+ε) x) -
      Mild.onTime D (MildKernel.φ ((D:ℝ)+ε) z)) (p.1.toNNReal,p.2) / |x-z|^H| ^ a
        ∂Clock.spaceTime D) =
      (∫⁻ s in Ioc (0:ℝ) D, ENNReal.ofReal (spatial a ((D:ℝ)+ε-s) x z)) *
      (ENNReal.ofReal (|x-z| ^ (H*a)))⁻¹ := by
  let f := Mild.onTime D (MildKernel.φ ((D:ℝ)+ε) x) - Mild.onTime D (MildKernel.φ ((D:ℝ)+ε) z)
  have ht : (D:ℝ) < (D:ℝ)+ε := lt_add_of_pos_right _ hε.1
  have hm : Measurable f := (MildKernel.good_onTime ht x).1.sub (MildKernel.good_onTime ht z).1
  have hp : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |f (p.1.toNNReal,p.2) / |x-z|^H| ^ a) :=
    (continuous_abs.measurable.comp ((hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
      measurable_snd)).div_const _)).ennreal_ofReal.pow_const _
  rw [Clock.spaceTime,lintegral_prod _ hp.aemeasurable,← lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne')]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsr : s.toNNReal ∈ Ioc 0 D :=
    ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  simp only [f,Pi.sub_apply,Mild.onTime,indicator_of_mem hsr,MildKernel.φ,Real.coe_toNNReal _ hs.1.le]
  exact space_scale ha _ _ x z hx (sub_pos.mpr (hs.2.trans_lt ht))

/-- Uniform spacetime mass of the scaled kernel difference at lags in (0,1]. -/
theorem delta_mass {D : ℝ≥0} {a H : ℝ} (hD : 0 < D) (ha : 1 < a)
    (hH : 0 < H) (hH' : H < min 1 ((3-a)/a)) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (x z ε : ℝ), 0 < |x-z| → ε ∈ Ioc (0:ℝ) 1 →
      (∫⁻ p, ENNReal.ofReal |(Mild.onTime D (MildKernel.φ ((D:ℝ)+ε) x) -
        Mild.onTime D (MildKernel.φ ((D:ℝ)+ε) z)) (p.1.toNNReal,p.2) / |x-z|^H| ^ a
          ∂Clock.spaceTime D) ≤ K := by
  refine ⟨ENNReal.ofReal (timeConstant ((D:ℝ)+1) a 0 H (Spatial.C a)),
    ENNReal.ofReal_lt_top,fun x z ε hx hε => ?_⟩
  have hq : 0 < |x-z| ^ (H*a) := Real.rpow_pos_of_pos hx _
  rw [space_raw ha hx hε,← div_eq_mul_inv, ENNReal.div_le_iff
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,← ENNReal.ofReal_mul' hq.le]
  exact shift_time (NNReal.coe_pos.mpr hD) ha hH hH' hε x z

end Unified.Regular
#print axioms Unified.Regular.heat_lip
#print axioms Unified.Regular.delta_mass
