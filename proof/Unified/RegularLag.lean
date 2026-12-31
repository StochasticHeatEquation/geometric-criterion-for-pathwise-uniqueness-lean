import Unified.RegularIterate
import Unified.RegularBudget
import Unified.RegularEndpoint

/-! Removing terminal heat regularization without requiring a pointwise
dominating kernel at the singular endpoint. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Shift Clock Gaussian Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {a j q γ : ℝ}

open Shift.Endpoint

def backwardCut (L a : ℝ) (p : ℝ × ℝ) := if p.1 < L then kernel a p else 0

theorem backwardCut_measurable (L a : ℝ) : Measurable (backwardCut L a) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (measurable_kernel _) measurable_const

theorem backwardCut_le (L a : ℝ) (p : ℝ × ℝ) : backwardCut L a p ≤ cut L a p := by
  unfold backwardCut
  split_ifs with h
  · rw [cut_eq h.le]
  exact zero_le

theorem backwardCut_liminf {L : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    backwardCut L a p ≤ liminf (fun k => backwardCut L a (p + (lag k,0))) atTop := by
  by_cases h : p.1 < L
  · rw [backwardCut,ite_eq_left h]
    rcases le_or_gt p.1 0 with hp|hp
    · rw [kernel_zero ha hp]
      exact zero_le
    have hl : Tendsto (fun k => p.1 + lag k) atTop (𝓝 p.1) := by
      simpa only [lag,add_zero] using (tendsto_const_nhds (x:=p.1)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    have hc : ContinuousAt (fun t : ℝ => ENNReal.ofReal (heatKernel t p.2) ^ a) p.1 := by
      unfold heatKernel
      refine ContinuousAt.congr (f := fun t => ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-p.2 ^ 2 / (2*t))) ^ a)
        (ENNReal.continuous_rpow_const.continuousAt.comp (ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop (disch := positivity)))) ?_
      filter_upwards [lt_mem_nhds hp] with t ht
      rw [ite_eq_left ht]
    apply le_of_eq
    symm
    apply Tendsto.liminf_eq
    refine (hc.tendsto.comp hl).congr' ?_
    filter_upwards [hl.eventually (gt_mem_nhds h)] with k hk
    simp only [backwardCut,Prod.fst_add,ite_eq_left (show p.1 + lag k < L from hk),
      kernel,Prod.snd_add,add_zero,Function.comp_apply]
  rw [backwardCut,ite_eq_right h]
  exact zero_le

theorem conv_lag {L : ℝ} {G : ℝ × ℝ → ℝ≥0∞} (hL : 0 < L)
    (ha : 1 ≤ a) (ha2 : a ≤ 2) (hG : Measurable G) (hf : (∫⁻ p, G p) < ∞) :
    ∀ᵐ p ∂volume, liminf (fun k => conv (backwardCut L a) G (p + (lag k,0))) atTop ≤
      conv (kernel a) G p := by
  let B := backwardCut L a
  let H := conv B G
  have hB := backwardCut_measurable L a
  have hm : Measurable H := measurable_conv hB hG
  have hm' (k) : Measurable (fun p => H (p + (lag k,0))) :=
    hm.comp (measurable_id.add_const _)
  have hi : (∫⁻ p, H p) ≠ ∞ := by
    rw [show H = conv (backwardCut L a) G from rfl, integral_conv hB hG]
    exact (ENNReal.mul_lt_top ((lintegral_mono (backwardCut_le L a)).trans_lt
      (cut_finite hL ha ha2)) hf).ne
  have he : H =ᵐ[volume] fun p => liminf (fun k => H (p+(lag k,0))) atTop := by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ hi (Measurable.liminf hm').aemeasurable ?_
    · filter_upwards with p
      have hkm (k) : Measurable (fun z => B (p + (lag k,0) - z) * G z) :=
        (hB.comp (measurable_const.sub measurable_id)).mul hG
      refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hkm)
      filter_upwards [ae_lt_top hG hf.ne] with z hz
      have ht := backwardCut_liminf (L:=L) (zero_lt_one.trans_le ha) (p-z)
      have hmono : Monotone (fun x : ℝ≥0∞ => x * G z) := fun _ _ h => mul_le_mul_left h _
      refine (hmono ht).trans_eq ?_
      refine (hmono.map_liminf_of_continuousAt (F:=atTop) (fun k => backwardCut L a (p-z+(lag k,0))) (ENNReal.continuous_mul_const hz.ne).continuousAt).trans ?_
      simp only [B,Function.comp_def,show ∀ k, p-z+(lag k,0) = p+(lag k,0)-z by intros; abel]
    · refine (lintegral_liminf_le hm').trans ?_
      simp only [lintegral_add_right_eq_self H]
      exact le_of_eq tendsto_const_nhds.liminf_eq
  filter_upwards [he] with p hp
  refine (le_of_eq hp.symm).trans (lintegral_mono fun z => mul_le_mul_left ?_ _)
  unfold B backwardCut
  split_ifs <;> simp

end Unified.Regular
