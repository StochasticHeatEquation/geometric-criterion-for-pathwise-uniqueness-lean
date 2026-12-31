import Unified.RebaseLaw

/-! A finite Lévy approximation for the power j = αγ of the density in
the Laplace equation. Its large jumps are those of index j, not index α.
At j = 1 the approximation is an exact deterministic drift. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Unified.Resolve

def psi (x : ℝ) := exp (-x) - 1 + x

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi
  linarith [add_one_le_exp (-x)]

theorem psi_le_square {x : ℝ} (hx : 0 ≤ x) : psi x ≤ x ^ 2 := by
  have h : exp (-x) * (x + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos _).le).trans_eq
      (by rw [← exp_add,neg_add_cancel,exp_zero])
  unfold psi
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) hx]

theorem psi_le_power {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    psi x ≤ x ^ q := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [psi,Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  rcases le_total x 1 with h|h
  · refine (psi_le_square hx.le).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx h hq'
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
  exact (show psi x ≤ x by unfold psi; linarith).trans
    ((Real.rpow_one x).symm.le.trans (rpow_le_rpow_of_exponent_le h hq))

structure CutLaw (j q d : ℝ) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  pos : ∀ᵐ z ∂ν, 0 ≤ z
  first : Integrable (fun z => z) ν
  b : ℝ
  dom : (∫ z, z ∂ν) ≤ b
  gap : (∫ z, 1 - exp (-z) ∂ν) ≤ b - 1/2
  approx : ∀ x : ℝ, 0 ≤ x →
    x^j - (b*x + ∫ z, (exp (-(x*z)) - 1) ∂ν) ∈ Icc 0 (d*x^q)

attribute [instance] CutLaw.finite

theorem CutLaw.drift_nonneg {j q d : ℝ} (l : CutLaw j q d) : 0 ≤ l.b :=
  (integral_nonneg_of_ae l.pos).trans l.dom

theorem exp_minus_integrable {M : Measure ℝ} [IsFiniteMeasure M] (hp : ∀ᵐ z ∂M, 0 ≤ z)
    {x : ℝ} (hx : 0 ≤ x) : Integrable (fun z => exp (-(x*z))-1) M := by
  apply (integrable_const (μ:=M) (1:ℝ)).mono' (by fun_prop)
  filter_upwards [hp] with z hz
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(exp_pos (-(x*z))).le,
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hz))]

private theorem small_marks (a : Stable.Index) {q d : ℝ} (hq : a.val < q) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun z => z^q) (Ioc (0:ℝ) r) (Stable.marks a) ∧
      (∫ z in Ioc (0:ℝ) r, z^q ∂Stable.marks a) ≤ d := by
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hp (n) : 0 < r n := by unfold r; positivity
  have hi (n) : IntegrableOn (fun z => z^q) (Ioc (0:ℝ) (r n)) (Stable.marks a) :=
    ((Stable.small_moment_iff a q (r:=r n+1) (by linarith [hp n])).mpr hq).mono_set
      (fun z hz => ⟨hz.1,by linarith [hz.2]⟩)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : (⋂ n, Ioc 0 (r n)) = ∅ := by
    ext z
    simp only [mem_iInter,mem_Ioc,notMem_empty,iff_false]
    intro h
    exact (not_le_of_gt (h 0).1) (ge_of_tendsto hr (.of_forall fun n => (h n).2))
  have ha : Antitone (fun n => Ioc 0 (r n)) := by
    intro i k hik
    exact Ioc_subset_Ioc_right (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hik) _))
  have h := tendsto_setIntegral_of_antitone (fun _ => measurableSet_Ioc) ha ⟨0,hi 0⟩
  rw [he,setIntegral_empty] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hd)).exists
  exact ⟨r n,hp n,hi n,hn.le⟩

theorem cutLaw_exists {j q d : ℝ} (hj : 1 ≤ j) (hq : j < q) (hq' : q ≤ 2)
    (hd : 0 < d) (hd' : d ≤ 1/2) : Nonempty (CutLaw j q d) := by
  rcases hj.eq_or_lt with rfl|hj
  · exact ⟨⟨0,inferInstance,by simp,by simp,1,by simp,by norm_num,fun x hx => by
      simp only [integral_zero_measure,rpow_one,one_mul,add_zero,sub_self,mem_Icc]
      exact ⟨le_rfl,mul_nonneg hd.le (rpow_nonneg hx _)⟩⟩⟩
  let a : Stable.Index := ⟨j,hj,hq.trans_le hq'⟩
  obtain ⟨r,hr,hi,he⟩ := small_marks a hq hd
  let ν := (Stable.marks a).restrict (Ioi r)
  have hν : IsFiniteMeasure ν := by
    have h : Integrable (fun _ => (1:ℝ)) ν := by
      simpa [ν,IntegrableOn] using (Stable.large_moment_iff a 0 hr).mpr (zero_lt_one.trans hj)
    exact (integrable_const_iff.mp h).resolve_left one_ne_zero
  have hz : ∀ᵐ z ∂ν, 0 ≤ z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h => hr.le.trans h.le
  let b := ∫ z, z ∂ν
  have ha (x : ℝ) (hx : 0 ≤ x) :
      x^j - (b*x + ∫ z, (exp (-(x*z)) - 1) ∂ν) ∈ Icc 0 (d*x^q) := by
    obtain ⟨hpsi,hl⟩ := Stable.laplace_compensator a hx
    have huv := setIntegral_union (Ioc_disjoint_Ioi (a:=0) (b:=r) le_rfl) measurableSet_Ioi
      (hpsi.integrableOn (s:=Ioc 0 r)) (hpsi.integrableOn (s:=Ioi r))
    rw [Ioc_union_Ioi_eq_Ioi hr.le,Measure.restrict_eq_self_of_ae_mem (μ:=Stable.marks a) (s:=Ioi 0) (by
      rw [ae_iff,show {z : ℝ | ¬ z ∈ Ioi (0:ℝ)} = Iic 0 by ext; simp,Stable.marks_nonpositive]),hl] at huv
    have ht : (∫ z, exp (-(x*z))-1+x*z ∂ν) =
        b*x + ∫ z, (exp (-(x*z)) - 1) ∂ν := by
      rw [integral_add (exp_minus_integrable hz hx) ((Stable.large_first a hr).const_mul _),
        integral_const_mul,add_comm,mul_comm x]
    rw [← ht,show x^j = x^a.val from rfl,huv,add_sub_cancel_right]
    refine ⟨integral_nonneg (fun z => psi_nonneg (x*z)),?_⟩
    apply le_trans (b:=∫ z in Ioc (0:ℝ) r, z^q * x^q ∂Stable.marks a)
    · apply integral_mono_ae hpsi.integrableOn (hi.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z h
      rw [mul_comm (z^q),← mul_rpow hx h.1.le]
      exact psi_le_power (mul_nonneg hx h.1.le) (hj.trans hq).le hq'
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right he (rpow_nonneg hx _)
  refine ⟨⟨ν,hν,hz,Stable.large_first a hr,b,le_rfl,?_,ha⟩⟩
  have h := (ha 1 zero_le_one).2
  simp only [one_rpow,mul_one,one_mul] at h
  rw [show (fun z : ℝ => 1 - exp (-z)) = (fun z => -(exp (-z)-1)) by funext; ring,
    integral_neg]
  linarith

end Unified.Resolve
