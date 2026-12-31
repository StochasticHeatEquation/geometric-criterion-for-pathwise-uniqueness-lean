import Unified.ResolveDecodePoly

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Unified.Resolve.Decode

def step (n : ℕ) := 1 / ((n:ℝ)+1)
lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
def poly (t : ℝ) (n : ℕ) := (approx t (step_pos n)).choose
def means (t : ℝ) (Y : ℝ → ℝ) (n : ℕ) := ∫ s, Y s * window t (step n) s ∂ν
def avg (t : ℝ) (Y : ℝ → ℝ) (n : ℕ) := ∫ s, Y s * (poly t n).eval (x s) ∂ν

variable {t : ℝ} {Y : ℝ → ℝ}

theorem means_eq (ht : 0 < t) (Y : ℝ → ℝ) (n : ℕ) :
    means t Y n = (∫ s in Ioc t (t+step n), exp (t-s) * Y s) / step n := by
  have hsub : Ioc t (t+step n) ⊆ Ioi 0 := fun _ hs => ht.trans hs.1
  rw [means,integral_ν,← integral_div]
  have he (s : ℝ) : x s * (Y s * window t (step n) s) =
      (Ioc t (t+step n)).indicator (fun s => exp (t-s) * Y s / step n) s := by
    by_cases hs : s ∈ Ioc t (t+step n)
    · rw [window,indicator_of_mem hs,indicator_of_mem hs,x,sub_eq_add_neg,exp_add]
      ring
    simp [window,hs]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hsub]

theorem approx_bound (hm : Measurable Y) (hb : ∀ s, ‖Y s‖ ≤ 1) (t : ℝ) (n : ℕ) :
    ‖means t Y n - avg t Y n‖ ≤ step n := by
  have h₁ := (iw t (step n)).bdd_mul hm.aestronglyMeasurable (ae_of_all ν hb)
  have h₂ := (int_poly (poly t n)).bdd_mul hm.aestronglyMeasurable (ae_of_all ν hb)
  rw [means,avg,← integral_sub h₁ h₂]
  apply le_trans _ (approx t (step_pos n)).choose_spec
  refine norm_integral_le_of_norm_le (((iw t (step n)).sub (int_poly (poly t n))).norm) ?_
  filter_upwards with s
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb s)

theorem avg_bound (ht : 0 < t) (hm : Measurable Y) (hb : ∀ s, ‖Y s‖ ≤ 1) (n : ℕ) :
    ‖avg t Y n‖ ≤ 2 := by
  have hv : ‖means t Y n‖ ≤ 1 := by
    rw [means_eq ht,norm_div,Real.norm_of_nonneg (step_pos n).le,div_le_iff₀ (step_pos n)]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (C:=1) ?_).trans ?_
    · intro s hs
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (exp_le_one_iff.mpr (sub_nonpos.mpr hs.1.le))).trans (hb s)
    rw [Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left (step_pos n).le]
  have ha := approx_bound hm hb t n
  have hs : step n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  linarith [norm_sub_norm_le (avg t Y n) (means t Y n),norm_sub_rev (avg t Y n) (means t Y n)]

theorem avg_tendsto (ht : 0 < t) (hm : Measurable Y) (hb : ∀ s, ‖Y s‖ ≤ 1)
    (hc : ContinuousWithinAt Y (Ici t) t) : Tendsto (avg t Y) atTop (𝓝 (Y t)) := by
  have hδ : Tendsto step atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall step_pos⟩
  have hv : Tendsto (means t Y) atTop (𝓝 (Y t)) := by
    have hd := Transport.right_mean (f:=fun s => exp (t-s)*Y s)
      (by fun_prop) (ContinuousWithinAt.mul (by fun_prop) hc)
    rw [sub_self,exp_zero,one_mul] at hd
    exact (hd.comp hδ).congr fun n => (means_eq ht Y n).symm
  have he : Tendsto (fun n => means t Y n - avg t Y n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hδ.mono_right nhdsWithin_le_nhds) (fun _ => norm_nonneg _) (approx_bound hm hb t)
  simpa using hv.sub he

end Unified.Resolve.Decode
