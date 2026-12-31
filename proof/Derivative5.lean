import Sharp5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

theorem Ds (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (D b) := by
  have h : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.mp hb).2
  unfold D
  fun_prop
theorem one (hb : ContDiff ℝ ∞ b) : ContDiff ℝ 1 b := hb.of_le (by simp)
def term (b : ℝ → ℝ) (z s : ℝ) := CertSign.K P.p P.d s * P.pulse b z s
theorem termInt (hb : Continuous b) (hz : 0 ≤ z) :
    IntegrableOn (P.term b z) (Ioi 0) := by
  have g := (P.int_shift hb (P.vr hz)).const_mul (P.Ω z)
  unfold IntegrableOn term pulse
  simpa only [mul_left_comm] using g

theorem repr (b : ℝ → ℝ) (z : ℝ) :
    P.sharp b z = P.pulse b z 0 - ∫ s in Ioi (0:ℝ), P.term (D b) z s := by
  have e : P.term (D b) z = fun s => P.Ω z *
      (CertSign.K P.p P.d s*shift (D b) (P.v z) s) := by
    funext s
    unfold term pulse
    ring
  rw [e,integral_const_mul]
  simp [sharp,RB,R,pulse,shift,arg,den,mul_sub]

theorem termDiff (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    HasDerivAt (fun x => ∫ s in Ioi (0:ℝ), P.term b x s)
      (P.d/z*(∫ s in Ioi (0:ℝ), P.term (D b) z s)) z := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F' := fun x s => P.d/x*P.term (D b) x s
  obtain ⟨M,hM,hm⟩ := compact_bound (Ds hb).continuous.continuousOn
  have hg : 0 < z/2 := by positivity
  have hs : Ioi (z/2) ∈ 𝓝 z := Ioi_mem_nhds (by linarith)
  have hi : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (P.term b x) μ := by
    filter_upwards [hs] with x hx
    exact (P.termInt hb.continuous (hg.trans (mem_Ioi.mp hx)).le).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' z) μ :=
    ((P.termInt (Ds hb).continuous hz.le).const_mul _).aestronglyMeasurable
  have g := P.core_int.mul_const (P.d/(z/2)*M)
  have ht : ∀ᵐ s ∂μ, ∀ x ∈ Ioi (z/2), ‖F' x s‖ ≤
      |CertSign.K P.p P.d s| * (P.d/(z/2)*M) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    intro x hx
    have hx0 := hg.trans (mem_Ioi.mp hx)
    have hp := P.dp
    have l := shift_le (P.vr hx0.le) (le_of_lt h) hm
    simp only [F',term,pulse,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos hp hx0),
      abs_of_nonneg (P.om hx0.le).1]
    rw [mul_left_comm,←mul_assoc (P.d/x)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul _ l (abs_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (P.om hx0.le).2).trans
      (div_le_div_of_nonneg_left hp.le hg (le_of_lt hx))
  have hd : ∀ᵐ s ∂μ, ∀ x ∈ Ioi (z/2), HasDerivAt (fun x => P.term b x s) (F' x s) x := by
    filter_upwards with s
    intro x hx
    have he := (P.pulse_diff (hb.differentiable (by simp)) (hg.trans (mem_Ioi.mp hx)) s).const_mul
      (CertSign.K P.p P.d s)
    simpa only [F',term,mul_left_comm] using he
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hi
    (P.termInt hb.continuous hz.le) hm' ht g hd).2
  simpa only [F',μ,integral_const_mul] using h

theorem sharp_diff (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    HasDerivAt (P.sharp b) (P.d/z * P.sharp (D b) z) z := by
  have h := (P.pulse_diff (hb.differentiable (by simp)) hz 0).sub (P.termDiff (Ds hb) hz)
  rw [P.repr (D b),mul_sub]
  exact h.congr_of_eventuallyEq (Eventually.of_forall (P.repr b))

theorem H_diff (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    HasDerivAt (P.H b) (P.sharp b z) z := by
  have h := P.sharp_cont (one hb)
  have hi : IntervalIntegrable (P.sharp b) volume 0 z :=
    (h.mono (by rw [uIcc_of_le hz.le];exact Icc_subset_Ici_self)).intervalIntegrable
  have hc := (P.sharp_diff hb hz).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    ⟨Ici 0,Ici_mem_nhds hz,h.aestronglyMeasurable measurableSet_Ici⟩ hc
#print axioms sharp_diff
#print axioms H_diff
end Gen.Par
