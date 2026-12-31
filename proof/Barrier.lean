import Mathlib
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace CertSign
set_option maxHeartbeats 1300000

theorem barrier {f H : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hc : Continuous H)
    (hn : ∀ s ≥ 0, 0 ≤ H s)
    (hd : ∀ s > 0, ∃ a, HasDerivAt H a s ∧ a + f s ≤ 0) :
    (∫ s in Ioi (0:ℝ), f s) ≤ H 0 := by
  by_cases hi : IntegrableOn f (Ioi 0)
  · refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi
      (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    let F := fun s => H s + ∫ t in (0:ℝ)..s, f t
    have hu : IntegrableOn f (uIcc 0 b) := by
      rw [uIcc_of_le hb,integrableOn_Icc_iff_integrableOn_Ioc]
      exact hi.mono_set Ioc_subset_Ioi_self
    have hp := intervalIntegral.continuousOn_primitive_interval hu
    rw [uIcc_of_le hb] at hp
    have hF (s : ℝ) (hs : s ∈ interior (Icc 0 b)) : ∃ a, HasDerivAt F a s ∧ a ≤ 0 := by
      rw [interior_Icc] at hs
      obtain ⟨a,ha,hn'⟩ := hd s hs.1
      have ht : IntervalIntegrable f volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr (hi.mono_set Ioc_subset_Ioi_self)
      have hsm : StronglyMeasurableAtFilter f (𝓝 s) volume :=
        ⟨Ioi 0,Ioi_mem_nhds hs.1,hf.aestronglyMeasurable measurableSet_Ioi⟩
      exact ⟨_,ha.add (intervalIntegral.integral_hasDerivAt_right ht hsm
        (hf.continuousAt (Ioi_mem_nhds hs.1))),hn'⟩
    have ha : AntitoneOn F (Icc 0 b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.continuousOn.add hp)
      · intro s hs
        obtain ⟨a,h,_⟩ := hF s hs
        exact h.differentiableAt.differentiableWithinAt
      · intro s hs
        obtain ⟨a,h,hs'⟩ := hF s hs
        exact h.deriv.le.trans hs'
    have he := ha (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
    simp only [F,intervalIntegral.integral_same,add_zero] at he
    exact (le_add_of_nonneg_left (hn b hb)).trans he
  · rw [integral_undef hi]
    exact hn 0 le_rfl

def K (p d s : ℝ) := (1-exp (-s/d))^(p-1) - 1
def H (p d s : ℝ) := 1 - (1-exp (-s/d))^p

variable {p d s : ℝ}

theorem base_pos (hd : 0 < d) (hs : 0 < s) : 0 < 1-exp (-s/d) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hd))

theorem dH (hd : 0 < d) (hs : 0 < s) (p : ℝ) :
    HasDerivAt (H p d) (-(p/d)*(H p d s+K p d s)) s := by
  have h := (((((hasDerivAt_id' s).neg.div_const d).exp).const_sub 1).rpow_const
    (p := p) (Or.inl (base_pos hd hs).ne')).const_sub 1
  convert h using 1 <;> try rfl
  unfold H K
  simp only [Pi.neg_apply]
  rw [show (1-exp (-s/d))^p = (1-exp (-s/d))^(p-1)*(1-exp (-s/d)) by
    rw [Real.rpow_sub_one (base_pos hd hs).ne',div_mul_cancel₀ _ (base_pos hd hs).ne']]
  <;> ring

theorem comparison {u u' : ℝ → ℝ} (hd : 0 < d) (hp : 0 < p)
    (hu : ∀ s, HasDerivAt u (u' s) s) (hc : Continuous u')
    (hn : ∀ s, 0 ≤ u s) (hle : ∀ s, u' s ≤ p/d*u s) :
    (∫ s in Ioi (0:ℝ), K p d s * u' s) ≤ u 0 := by
  have hz : H p d 0 * u 0 = u 0 := by simp [H,Real.zero_rpow hp.ne']
  have ht : Continuous (H p d) :=
    continuous_const.sub ((continuous_const.sub (by fun_prop : Continuous (fun s : ℝ => exp (-s/d)))).rpow_const
      (fun _ => Or.inr hp.le))
  have hf : ContinuousOn (K p d) (Ioi 0) := by
    intro s hs
    exact (((continuousAt_const.sub (by fun_prop : ContinuousAt (fun t : ℝ => exp (-t/d)) s)).rpow_const
      (p := p-1) (Or.inl (base_pos hd hs).ne')).sub continuousAt_const).continuousWithinAt
  refine le_trans (barrier (H := fun s => H p d s * u s) (hf.mul hc.continuousOn)
    (ht.mul (continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt)) ?_ ?_) hz.le
  · intro s hs
    have hb : 0 ≤ 1-exp (-s/d) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
    exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one hb
      (sub_le_self _ (exp_pos _).le) hp.le)) (hn s)
  · intro s hs
    refine ⟨_,(dH hd hs p).mul (hu s),?_⟩
    have hq : 0 ≤ H p d s + K p d s := by
      unfold H K
      linarith only [Real.rpow_le_rpow_of_exponent_ge (base_pos hd hs)
        (sub_le_self _ (exp_pos _).le) (show p-1 ≤ p by linarith)]
    linarith only [mul_le_mul_of_nonneg_left (hle s) hq]
end CertSign
