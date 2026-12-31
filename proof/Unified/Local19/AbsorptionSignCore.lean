import Unified.Local19.AbsorptionSignFlow
import Unified.Local19.AbsorptionSignDelay
/-! The endpoint sign is a subgradient even at zero. The previous value is
transported by the heat semigroup and controlled in L¹. Only the new source
has to be compared with the current source times the step length. -/
noncomputable section
open MeasureTheory SheTheorem Filter Set
open scoped Topology NNReal ENNReal
namespace Unified.Local19.AbsorptionSign
variable {δ s t h : ℝ} {a : Source}


def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgn_le (x y : ℝ) : sgn x * y ≤ |y| := by
  unfold sgn
  split_ifs
  · simpa using le_abs_self y
  · simpa using neg_le_abs y
  · simp

theorem sgn_self (x : ℝ) : sgn x * x = |x| := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sgn,h,not_lt.mpr h.le,abs_of_neg h]
  · simp [h,sgn]
  · simp [sgn,h,abs_of_pos h]

def pair (δ : ℝ) (a : Source) (p : Plane) :=
  sgn (flow δ a p.1 p.2) * a p

theorem pair_int (ma : Measurable a) (i : Integrable a) (δ : ℝ) :
    Integrable (pair δ a) := by
  have m : Measurable (pair δ a) := by
    have g : Measurable (fun p : Plane => flow δ a p.1 p.2) := flow_meas ma δ
    exact (Measurable.ite (measurableSet_lt measurable_const g) measurable_const
      (Measurable.ite (measurableSet_lt g measurable_const) measurable_const measurable_const)).mul ma
  refine i.abs.mono' m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  unfold pair sgn
  split_ifs <;> simp

def size (δ : ℝ) (a : Source) (t : ℝ) := N (flow δ a t)

theorem size_int (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (x y : ℝ) :
    IntervalIntegrable (size δ a) volume x y := by
  apply intervalIntegrable_iff.mpr
  rw [uIoc]
  have m : Measurable (size δ a) :=
    (flow_meas ma δ).norm.stronglyMeasurable.integral_prod_right'.measurable
  exact (integrable_const (N a)).mono_nonneg m.aestronglyMeasurable
    (ae_of_all _ fun t => integral_nonneg fun _ => abs_nonneg _)
    (ae_of_all _ fun t => (flow_bound hd ma i t).2)

theorem last (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (h : s < t) :
    size δ a t ≤ size δ a s + ∫ v in Ioc s t, N (row a v) := by
  obtain ⟨k,b⟩ := contract (mul_pos hd (sub_pos.mpr h)) (flow_bound hd ma i s).1
  obtain ⟨j,c⟩ := recent_bound hd ma i s t
  refine le_trans ?_ (add_le_add b c)
  unfold N
  rw [← integral_add k.abs j.abs]
  refine integral_mono_ae (flow_bound hd ma i t).1.abs (k.abs.add j.abs) ?_
  filter_upwards [increment hd ma i h] with x e
  rw [e]
  exact abs_add_le _ _

theorem step (hd : 0 < δ) (ma : Measurable a) (i : Integrable a) (hh : 0 < h)
    (ir : Integrable (residual δ a h)) :
    ∀ᵐ t ∂volume, size δ a t ≤ size δ a (t-h) +
      h * (∫ x, pair δ a (t,x)) + ∫ x, residual δ a h (t,x) := by
  filter_upwards [rows ir,rows (pair_int ma i δ)] with t it ip
  obtain ⟨k,b⟩ := contract (mul_pos hd (sub_pos.mpr (sub_lt_self t hh)))
    (flow_bound hd ma i (t-h)).1
  refine le_trans ?_ (add_le_add (add_le_add b le_rfl) le_rfl)
  unfold N
  change Integrable (fun x => pair δ a (t,x)) at ip
  change Integrable (fun x => residual δ a h (t,x)) at it
  rw [← integral_const_mul,← integral_add' k.abs (ip.const_mul h),← integral_add'
    (k.abs.add (ip.const_mul h)) it]
  refine integral_mono_ae (flow_bound hd ma i t).1.abs ((k.abs.add (ip.const_mul h)).add it) ?_
  filter_upwards [increment hd ma i (sub_lt_self t hh),
    (mat_set_int hd ma i t (Ioc (t-h) t)).prod_left_ae] with x e ix
  have il : IntegrableOn (fun r => lag δ a r (t,x)) (Ioc 0 h) := by
    have u : IntervalIntegrable (fun v => mat δ a t (v,x)) volume (t-h) t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_self t hh.le)).mpr ix
    have c := u.comp_sub_left t
    rw [sub_self,sub_sub_cancel] at c
    simpa only [lag,mat,sub_sub_cancel] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp c.symm
  have errBound : |recent δ a (t-h) t x - h * a (t,x)| ≤ residual δ a h (t,x) := by
    rw [recent_lag δ a t hh]
    have e' : (∫ _ in Ioc 0 h, a (t,x)) = h * a (t,x) := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le hh.le,sub_zero,smul_eq_mul]
    rw [← e',← integral_sub il (integrable_const _)]
    exact abs_integral_le_integral_abs
  let w := flow δ a t x
  let y := K (δ*(t-(t-h))) (flow δ a (t-h)) x
  let r := recent δ a (t-h) t x
  change |w| ≤ |y| + h * (sgn w * a (t,x)) + residual δ a h (t,x)
  calc
    |w| = sgn w * y + h * (sgn w * a (t,x)) + sgn w * (r - h * a (t,x)) := by
      rw [← sgn_self w]
      have eq : w = y+r := e
      rw [eq]
      ring
    _ ≤ _ := add_le_add (add_le_add (sgn_le _ _) le_rfl) ((sgn_le _ _).trans errBound)

set_option maxHeartbeats 850000 in
theorem raw_sign (hd : 0 < δ) (ma : Measurable a) (i : Integrable a)
    (z : ∀ p : Plane, p.1 ≤ 0 → a p = 0) :
    size δ a 1 ≤ ∫ t in Ioc 0 1, ∫ x, pair δ a (t,x) := by
  let F := size δ a
  have fi := size_int hd ma i
  have fz (t : ℝ) (ht : t ≤ 0) : F t = 0 := by
    have e (v x : ℝ) : mat δ a t (v,x) = 0 := by
      rcases le_total t v with u|u
      · exact mat_zero hd u x
      · simp [mat,K,row,show ∀ y, a (v,y) = 0 from fun y => z (v,y) (u.trans ht)]
    simp [F,size,N,flow,e]
  let B := ∫ t in Ioc 0 1, ∫ x, pair δ a (t,x)
  by_contra! fail
  let ε := (F 1-B)/3
  have ep : 0 < ε := div_pos (sub_pos.mpr fail) (by norm_num)
  have cont := ((rows_int i).continuous_primitive 1).continuousAt (x:=1)
  obtain ⟨d,dp,tail⟩ := Metric.eventually_nhds_iff.mp
    (cont.eventually (Metric.ball_mem_nhds _ ep))
  obtain ⟨h,⟨hp,hh⟩,ir,b⟩ := ((show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 d from Ioo_mem_nhdsGT dp).and
    (residual_estimate ma i hd ep)).exists
  have low : h*(F 1-ε) ≤ ∫ t in (1-h)..1, F t := by
    have l := sub_le_self (1:ℝ) hp.le
    rw [intervalIntegral.integral_of_le l]
    have r : (∫ _ in Ioc (1-h) 1, F 1-ε) = h*(F 1-ε) := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le l,smul_eq_mul,sub_sub_cancel]
    rw [← r]
    have jf : IntegrableOn F (Ioc (1-h) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le l).mp (fi (1-h) 1)
    refine integral_mono_ae (integrable_const (F 1-ε)) jf ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases ht.2.eq_or_lt with e|e
    · exact e.symm ▸ sub_le_self _ ep.le
    have y := tail (show dist t 1 < d from by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr e)]; linarith [ht.1])
    change dist (∫ x in (1:ℝ)..t, N (row a x)) (∫ x in (1:ℝ)..1, N (row a x)) < ε at y
    rw [Real.dist_eq,intervalIntegral.integral_same,sub_zero,
      intervalIntegral.integral_symm,abs_neg,intervalIntegral.integral_of_le e.le] at y
    have r := (le_abs_self _).trans_lt y
    exact sub_le_iff_le_add.mpr ((last hd ma i e).trans (add_le_add le_rfl r.le))
  have pi := (show Integrable (pair δ a) (volume.prod volume) from pair_int ma i δ).integral_prod_left
  have ri := (show Integrable (residual δ a h) (volume.prod volume) from ir).integral_prod_left
  have j : IntegrableOn (fun t => F (t-h)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (by simpa using (fi (0-h) (1-h)).comp_sub_right h)
  have upper := integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (fi 0 1))
    ((j.add (pi.const_mul h).integrableOn).add ri.integrableOn)
    (ae_restrict_of_ae (step hd ma i hp ir))
  rw [integral_add' (j.add (pi.const_mul h).integrableOn) ri.integrableOn,
    integral_add' j (pi.const_mul h).integrableOn,integral_const_mul] at upper
  have r := (setIntegral_le_integral (s:=Ioc 0 1) ri (ae_of_all _ fun _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _))
  change (∫ p, residual δ a h p ∂volume.prod volume) ≤ h*ε at b
  rw [integral_prod _ (show Integrable (residual δ a h) (volume.prod volume) from ir)] at b
  have diff : (∫ t in Ioc 0 1, F t) - (∫ t in Ioc 0 1, F (t-h)) =
      ∫ t in (1-h)..1, F t := by
    rw [← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_right,
      intervalIntegral.integral_interval_sub_interval_comm' (fi _ _) (fi _ _) (fi _ _),
      intervalIntegral.integral_of_le
        (sub_le_self (0:ℝ) hp.le),setIntegral_eq_zero_of_forall_eq_zero
          (t:=Ioc (0-h) 0) (f:=size δ a) (fun t ht => fz t ht.2),sub_zero]
  rw [← diff] at low
  have e : h*(F 1-ε) ≤ h*B + h*ε := by
    refine low.trans (sub_le_iff_le_add'.mpr ?_)
    rw [← add_assoc]
    exact upper.trans (add_le_add le_rfl (r.trans b))
  rw [← mul_add] at e
  have q := le_of_mul_le_mul_left e hp
  unfold ε at q
  have : F 1 ≤ B := by linarith
  exact fail.not_ge this

end Unified.Local19.AbsorptionSign
