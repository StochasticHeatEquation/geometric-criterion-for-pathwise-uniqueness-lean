import Unified.ResolveWalsh
import Unified.ResolvePoissonTilt
import Unified.RenewWalshTerminal
import Unified.RenewJumpOperator
import Unified.Local16.RegBoundsTrue

open MeasureTheory ProbabilityTheory SheTheorem Unified Unified.Shift Unified.Resolve
open Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {μ : FM} {u z : Paths.Field Ω}

open Unified.Stable Unified.Mild
variable {a : Index} {D : MarkedPRM a P F} {I : ℝ≥0 → Ω → ℝ}
    {t T : ℝ≥0} {r : ℝ} {f : Probe}

def JumpEquationAt (D : MarkedPRM a P F) (μ : FM) (X : Paths.Process Ω)
    (u : Paths.Field Ω) : Prop :=
  ∀ f, Gaussian.IsTest f → LocalIdentity D 1 μ X u f

theorem linear_jump_operator (hpredict : Paths.PredictableField F.predictable u)
    (hc : ∀ᵐ ω ∂P, ∀ T, (∫⁻ p, Clock.power u (a.val*1) ω p ∂Clock.spaceTime T) < ∞)
    (eqn : JumpEquationAt D μ X u)
    (T : ℝ≥0) :
    ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
      ∃ I, Compensated D (timeMarkField 1 u f) I ∧ J f =ᵐ[P] I T := by
  classical
  have hγ : (0:ℝ) ≤ 1 := zero_le_one
  have hex (f : Test) : ∃ I, Good f → Compensated D (timeMarkField 1 u f) I := by
    by_cases hf : Good f
    · obtain ⟨hm,B,hb⟩ := hf
      obtain ⟨I,hi,_⟩ := (D.exists_compensated_iff
        (timeMarkField_predictable hpredict 1 hm)).mpr
          (timeMarkField_localCost hpredict hγ hb hc)
      exact ⟨I,fun _ ↦ hi⟩
    · exact ⟨0, fun hx ↦ (hf hx).elim⟩
  choose I hi using hex
  have hadd {f g : Test} (hf : Good f) (hg : Good g) :
      I (f + g) T =ᵐ[P] I f T + I g T := by
    have ha := (hi f hf).add (hi g hg)
    have he : timeMarkField 1 u f + timeMarkField 1 u g = timeMarkField 1 u (f+g) := by
      ext z
      simp [timeMarkField,add_mul]
    rw [he] at ha
    filter_upwards [(hi _ (hf.add hg)).unique ha] with ω hw
    exact hw T
  refine ⟨fun f ↦ I f T, ⟨?_,fun hf hg ↦ hadd hf hg,?_,?_⟩,fun f hf ↦ ⟨I f,hi f hf,EventuallyEq.rfl⟩⟩
  · have hz : Good 0 := ⟨measurable_const,0,fun z ↦ by simp⟩
    have he := hadd hz hz
    rw [zero_add] at he
    filter_upwards [he] with ω hw
    exact (add_left_cancel ((add_zero _).trans hw)).symm
  · intro f g B hm hb hg hl
    have hcost : LocalCost a P (timeMarkField 1 u (fun _ ↦ B)) :=
      timeMarkField_localCost hpredict hγ (fun _ ↦ le_rfl) hc
    refine Compensated.dominated (fun n ↦ hi (f n) ⟨hm n,B,hb n⟩) (hi g hg) hcost ?_ ?_ T
    · intro n z
      simp only [timeMarkField,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hb n _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
    · intro z
      exact ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
  · intro s t hst ht f hf
    obtain ⟨_,L,hL,he⟩ := eqn f hf
    filter_upwards [he,(hi _ (good_block s t hf)).unique (hL.block hst)] with ω hw heq
    have ha := heq T
    rw [min_eq_left ht,min_eq_left (hst.trans ht)] at ha
    rw [ha]
    obtain ⟨_, _, hs, es⟩ := hw s
    obtain ⟨_, _, ht', et⟩ := hw t
    have hsub := ht'.mono_set (Ioc_subset_Ioc_left s.coe_nonneg)
    refine ⟨hsub, ?_⟩
    have hu := setIntegral_union (s := Ioc (0 : ℝ) s) (t := Ioc (s : ℝ) t)
      (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
      measurableSet_Ioc hs hsub
    rw [Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr hst)] at hu
    rw [et,es,hu]
    ring


def JumpTerm (D : MarkedPRM a P F) (μ : FM) (X : Paths.Process Ω)
    (u : Paths.Field Ω) : Prop :=
  ∀ (T : ℝ≥0) (f : ℝ →ᵇ ℝ), Integrable f →
    ∃ I, Compensated D (timeMarkField 1 u (backward T T f)) I ∧
      ∀ᵐ ω ∂P, Gaussian.pair (X T ω) f = Gaussian.pair μ (heat f T) + I T ω

theorem linear_jump_terminal (path : RandomPaths P F a.val (fun _ => μ) X z)
    (hpredict : Paths.PredictableField F.predictable u)
    (hc : ∀ᵐ ω ∂P, ∀ T, (∫⁻ p, Clock.power u a.val ω p ∂Clock.spaceTime T) < ∞)
    (eqn : JumpEquationAt D μ X u) :
    JumpTerm D μ X u := by
  intro T f hf
  obtain ⟨J,op,hJ⟩ := linear_jump_operator hpredict (by simpa only [mul_one] using hc) eqn T
  obtain ⟨I,hi,hj⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨I,hi,?_⟩
  filter_upwards [random_terminal op path f hf,hj] with ω hw e
  rw [← e]
  exact hw

theorem linear_mark_terminal (h : JumpTerm D μ X u) (f : Probe) (hT : (T:ℝ) < r) :
    ∃ I, Compensated D (flowMark 1 u f r T) I ∧
      ∀ᵐ ω ∂P, Gaussian.pair (X T ω) (f.flow (r-T)).f = Gaussian.pair μ (f.flow r).f +
        I T ω := by
  obtain ⟨I,hi,he⟩ := h T _ (f.flow (r-T)).int
  rw [f.flow_backward hT] at hi
  simp_rw [f.flow_heat hT] at he
  exact ⟨I,hi,he⟩

theorem linear_mark_pair (h : JumpTerm D μ X u) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark 1 u f r T) I) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, Gaussian.pair (X t ω) (f.flow (r-t)).f = Gaussian.pair μ (f.flow r).f +
      I t ω := by
  obtain ⟨J,hj,he⟩ := linear_mark_terminal h f ((NNReal.coe_le_coe.mpr ht).trans_lt hT)
  have hk := hi.sub (hi.after t)
  rw [flowMark_cut 1 u f r ht] at hk
  filter_upwards [he,hj.unique hk] with ω hw hx
  simpa only [hx t,Pi.sub_apply,min_self,sub_self,sub_zero] using hw

theorem linear_mark_pos (h : JumpTerm D μ X u) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark 1 u f r T) I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ Gaussian.pair μ (f.flow r).f + I t ω := by
  let d := fun _ω : Ω => Gaussian.pair μ (f.flow r).f
  let J := D.integral hi.localCost hi.predictable
  have he := hi.isIntegral.unique (D.integral_spec hi.localCost hi.predictable)
  have hp (s : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ d ω + J (min s T) ω := by
    filter_upwards [linear_mark_pair h hT hi (min_le_right s T),he] with ω hw hj
    change 0 ≤ Gaussian.pair μ (f.flow r).f + D.integral _ _ _ _
    rw [← hj,← hw]
    exact (f.flow _).pair_nonneg _
  filter_upwards [he,hp T,ae_all_iff.mpr (fun n => hp (denseSeq ℝ≥0 n))] with ω hw hω hn t ht
  change 0 ≤ d ω + I t ω
  rw [hw t]
  change 0 ≤ d ω + J t ω
  rcases ht.eq_or_lt with ht|ht
  · simpa [ht] using hω
  by_contra! hlt
  have hc : ContinuousWithinAt (fun s => d ω + J s ω) (Ioi t) t :=
    continuousWithinAt_const.add ((D.integral_cadlag hi.localCost hi.predictable ω).isRightContinuous t)
  have hl : ∀ᶠ s in 𝓝[>] t, d ω + J s ω < 0 := hc.eventually (gt_mem_nhds hlt)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  obtain ⟨_,⟨i,rfl⟩,hl',hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between
    (lt_min (show t < b from hb) ht)
  have hx := hn i
  rw [min_eq_left (lt_min_iff.mp hu).2.le] at hx
  exact (not_lt.mpr hx) (hb' ⟨hl',(lt_min_iff.mp hu).1⟩)

theorem linear_mark_bound (h : JumpTerm D μ X u) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark 1 u f r T) I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Laplace.weight a (flowMark 1 u f r T) I
      (fun ω => Gaussian.pair μ (f.flow r).f) t ω ≤ 1 := by
  filter_upwards [linear_mark_pos h hT hi] with ω hw t ht
  rw [Laplace.weight,Real.exp_le_one_iff]
  have hp : 0 ≤ Laplace.area a (flowMark 1 u f r T) t ω :=
    integral_nonneg fun _ => Laplace.psi_nonneg _
  linarith [hw t ht]

theorem linear_mark_weight (h : JumpTerm D μ X u) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark 1 u f r T) I) (ht : t ≤ T) :
    tilt X u a.val a.val f r t =ᵐ[P] Laplace.weight a (flowMark 1 u f r T) I
      (fun ω => Gaussian.pair μ (f.flow r).f) t := by
  filter_upwards [linear_mark_pair h hT hi ht,flowMark_area hi ht] with ω hw he
  rw [tilt,Probe.test,hw,Laplace.weight,← Real.exp_add,he,mul_one,charge_eq]
  congr 1
  ring



theorem linear_jump_tilt (h : JumpTerm D μ X u) :
    Resolve.TiltEquation P F X u a.val a.val := by
  intro f r s t hst ht A hA
  obtain ⟨I,hi,_⟩ := linear_mark_terminal h f ht
  have hd : Measurable[F 0] (fun ω => Gaussian.pair μ (f.flow r).f) :=
    measurable_const
  have hd0 : ∀ᵐ ω ∂P, 0 ≤ Gaussian.pair μ (f.flow r).f :=
    ae_of_all _ fun _ => (f.flow r).pair_nonneg _
  refine (integral_congr_ae (ae_restrict_of_ae (linear_mark_weight h ht hi le_rfl))).trans ?_
  exact (hi.weight_event (flowMark_nonneg 1 u f r t) hd hd0 (linear_mark_bound h ht hi)
    hst le_rfl hA).trans (integral_congr_ae (ae_restrict_of_ae (linear_mark_weight h ht hi hst).symm))


end SHEUnified.Group19
end

#check @SHEUnified.Group19.JumpEquationAt
#print axioms SHEUnified.Group19.JumpEquationAt
#check @SHEUnified.Group19.linear_jump_operator
#print axioms SHEUnified.Group19.linear_jump_operator
#check @SHEUnified.Group19.JumpTerm
#print axioms SHEUnified.Group19.JumpTerm
#check @SHEUnified.Group19.linear_jump_terminal
#print axioms SHEUnified.Group19.linear_jump_terminal
#check @SHEUnified.Group19.linear_mark_terminal
#print axioms SHEUnified.Group19.linear_mark_terminal
#check @SHEUnified.Group19.linear_mark_pair
#print axioms SHEUnified.Group19.linear_mark_pair
#check @SHEUnified.Group19.linear_mark_pos
#print axioms SHEUnified.Group19.linear_mark_pos
#check @SHEUnified.Group19.linear_mark_bound
#print axioms SHEUnified.Group19.linear_mark_bound
#check @SHEUnified.Group19.linear_mark_weight
#print axioms SHEUnified.Group19.linear_mark_weight
#check @SHEUnified.Group19.linear_jump_tilt
#print axioms SHEUnified.Group19.linear_jump_tilt
