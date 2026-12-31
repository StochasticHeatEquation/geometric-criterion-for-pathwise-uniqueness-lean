import Transform5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

theorem contR (hb : ContDiff ℝ 1 b) : ContinuousOn (P.RB b) (Icc (0:ℝ) 1) := by
  have hc := dSmooth hb
  obtain ⟨M,_,hm⟩ := compact_bound hc.continuousOn
  refine hb.continuous.continuousOn.sub (continuousOn_of_dominated
    (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun v s => CertSign.K P.p P.d s*shift (D b) v s)
    (fun v hv => (P.int_shift hc hv).aestronglyMeasurable) ?_ (P.core_int.mul_const M) ?_)
  · intro v hv
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (shift_le hv (le_of_lt hs) hm) (abs_nonneg _)
  · filter_upwards with s
    have hd : ContinuousOn (fun v => den v s) (Icc (0:ℝ) 1) := by unfold den; fun_prop
    have ha : ContinuousOn (fun v => arg v s) (Icc (0:ℝ) 1) :=
      (continuousOn_id.mul continuousOn_const).div hd (fun _ hv => (den_pos hv s).ne')
    exact continuousOn_const.mul (((hd.inv₀ (fun _ hv => (den_pos hv s).ne')).pow 6).mul
      (hc.comp_continuousOn ha))

theorem contV : ContinuousOn P.v (Ici 0) := by
  have h : Continuous (fun z : ℝ => z^P.d) :=
    continuous_id.rpow_const (fun _ => Or.inr P.dp.le)
  exact h.continuousOn.div (continuous_const.add h).continuousOn (fun x hx =>
    (add_pos_of_pos_of_nonneg P.lp (rpow_nonneg hx _)).ne')

theorem sharp_cont (hb : ContDiff ℝ 1 b) : ContinuousOn (P.sharp b) (Ici 0) :=
  ((continuousOn_const.sub P.contV).pow 6).mul
    ((P.contR hb).comp P.contV (fun _ hz => P.vr hz))

def pulse (b : ℝ → ℝ) (z s : ℝ) := P.Ω z * shift b (P.v z) s

theorem pulse_eq (hz : 0 < z) (s : ℝ) (b : ℝ → ℝ) :
    P.pulse b z s = (1/2:ℝ)^6 * shift b (1/2) (P.d*log z - log P.Lambda + s) := by
  have ha := P.lp
  have hz' : 0 < z^P.d := by positivity
  have e : exp (P.d*log z - log P.Lambda + s) = z^P.d/P.Lambda*exp s := by
    rw [exp_add,exp_sub,exp_log ha,mul_comm P.d,← Real.rpow_def_of_pos hz]
  have g : den (P.v z) s = (P.Lambda+z^P.d*exp s)/(P.Lambda+z^P.d) := by
    unfold den v
    field_simp
    ring
  have j : den (1/2) (P.d*log z - log P.Lambda + s) =
      (P.Lambda+z^P.d*exp s)/(2*P.Lambda) := by
    unfold den
    rw [e]
    field_simp
    ring
  have k : arg (P.v z) s = arg (1/2) (P.d*log z-log P.Lambda+s) := by
    unfold arg
    rw [g,j,e]
    unfold v
    field_simp
  unfold pulse Ω shift
  rw [k,g,j]
  unfold v
  field_simp
  <;> ring

theorem pulse_diff (hb : Differentiable ℝ b) (hz : 0 < z) (s : ℝ) :
    HasDerivAt (fun x => P.pulse b x s) (P.d/z * P.pulse (D b) z s) z := by
  have g := (((Real.hasDerivAt_log hz.ne').const_mul P.d).sub_const (log P.Lambda)).add_const s
  have h := ((shift_deriv (by norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) 1) hb _).comp z g).const_mul ((1/2:ℝ)^6)
  rw [P.pulse_eq hz s (D b)]
  convert h.congr_of_eventuallyEq (f₁ := fun x => P.pulse b x s)
    ((eventually_gt_nhds hz).mono (fun _ hx => P.pulse_eq hx s b)) using 1
  ring
#print axioms sharp_cont
#print axioms pulse_diff
end Gen.Par
