import Unified.ConvKernel

/-! Heat atom control and iteration of a short-window absorption estimate. -/
open Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Couple.Lip

def heatNorm (d : ℝ≥0) : ℝ := Real.sqrt (Real.sqrt (d:ℝ) / Real.sqrt Real.pi)

theorem atom_le {r T d s : ℝ≥0} (y : ℝ) (hs : r ≤ s) (ht : T ≤ r + d) :
    ‖Conv.atom T s y‖ ≤ heatNorm d := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Conv.atom_norm_sq,Real.sq_sqrt (by positivity)]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have h := NNReal.coe_le_coe.mpr ht
  rw [NNReal.coe_add] at h
  linarith [NNReal.coe_le_coe.mpr hs]

private lemma small_step (C : ℝ≥0∞) (B : ℝ) :
    ∃ d : ℝ≥0, 0 < d ∧ C.toReal * (ENNReal.ofReal (B * heatNorm d)).toReal < 1 := by
  have h : Continuous (fun d : ℝ≥0 => C.toReal * max (B * heatNorm d) 0) := by
    unfold heatNorm
    fun_prop
  have h0 : C.toReal * max (B * heatNorm 0) 0 < 1 := by simp [heatNorm]
  have he := (h.continuousWithinAt (s:=Ioi (0:ℝ≥0))).eventually (gt_mem_nhds h0)
  obtain ⟨d,hl,hd⟩ := (he.and (show ∀ᶠ d in 𝓝[>] (0:ℝ≥0), 0 < d from self_mem_nhdsWithin)).exists
  exact ⟨d,hd,by rw [ENNReal.toReal_ofReal']; exact hl⟩

theorem all_windows {f : ℝ≥0 → ℝ≥0∞} {N : ℝ≥0} {C : ℝ≥0∞} {B : ℝ}
    (hC : C ≠ ∞) (hf : ∀ T, f T ≠ ∞) (h0 : f 0 = 0)
    (hstep : ∀ (r T d : ℝ≥0), T ≤ N → T ≤ r + d → f r = 0 →
      f T ≤ C * (ENNReal.ofReal (B * heatNorm d) * f T)) : f N = 0 := by
  obtain ⟨d,hd,hl⟩ := small_step C B
  have hclose (r T : ℝ≥0) (ht : T ≤ N) (htr : T ≤ r+d) (hr : f r = 0) : f T = 0 := by
    by_contra hne
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf T))) (hstep r T d ht htr hr)
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,← mul_assoc] at h
    exact (mul_lt_of_lt_one_left (ENNReal.toReal_pos hne (hf T)) hl).not_ge h
  have hi (n : ℕ) : ∀ T : ℝ≥0, T ≤ N → T ≤ n*d → f T = 0 := by
    induction n with
    | zero =>
      intro T _ ht
      simp only [Nat.cast_zero,zero_mul,nonpos_iff_eq_zero] at ht
      exact ht.symm ▸ h0
    | succ n ih =>
      intro T ht hn
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      rcases le_total T (n*d) with le|le
      · exact ih T ht le
      exact hclose (n*d) T ht hn (ih _ (le.trans ht) le_rfl)
  obtain ⟨n,hn⟩ := exists_nat_gt (N / d)
  exact hi n N le_rfl ((div_lt_iff₀ hd).mp hn).le

end Unified.Couple.Lip
