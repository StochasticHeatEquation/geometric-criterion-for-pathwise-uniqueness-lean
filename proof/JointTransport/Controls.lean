import Unified.Theory06.VagueTransform
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/- A single countable set of controls, chosen before any limit law
and before the two random densities are known. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Unified.JointTransport.Rigidity
open Theory06.Vague

def control (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ x, 0 ≤ f x

def rich (C : Set (ℝ → ℝ)) : Prop :=
  (∀ f ∈ C, control f) ∧ ∀ h : ℝ → ℝ, AEMeasurable h volume →
    (∀ᵐ x ∂volume, 0 ≤ h x) → ∃ f : ℕ → ℝ → ℝ, (∀ n, f n ∈ C) ∧
    ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (h x))

set_option maxHeartbeats 800000 in
theorem countable_controls : ∃ C : Set (ℝ → ℝ), C.Countable ∧ rich C := by
  classical
  let Q := Lp ℝ 1 (volume : Measure ℝ)
  let S := {x : Q | ∃ f : ℝ → ℝ, x =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  letI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology Q := by unfold Q; infer_instance
  have sd : Dense S := Lp.dense_hasCompactSupport_contDiff (by simp)
  obtain ⟨T,ts,tc,td⟩ := sd.exists_countable_dense_subset
  choose g ge gc gs using fun x : T => ts x.property
  let test (x : T) (y : ℝ) := g x y * g x y
  letI : Countable T := tc.to_subtype
  refine ⟨range test,countable_range test,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(gs x).mul (gs x),(gc x).mul_right (f':=g x),fun y => mul_self_nonneg _⟩
  intro h mh nh
  let a := fun x => Real.sqrt (h x)
  have ma : AEMeasurable a volume := Real.continuous_sqrt.measurable.comp_aemeasurable mh
  let K := fun n : ℕ => Icc (-(n:ℝ)) (n:ℝ)
  let cut := fun n : ℕ => (K n).indicator (fun x => min (a x) (n:ℝ))
  have hc (n : ℕ) : Integrable (cut n) volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    refine (integrable_const (μ:=volume.restrict (K n)) (n:ℝ)).mono'
      (ma.restrict.min aemeasurable_const).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (le_min (Real.sqrt_nonneg _) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  let u (n : ℕ) : Q := (memLp_one_iff_integrable.mpr (hc n)).toLp (cut n)
  have ue (n : ℕ) : (u n : ℝ → ℝ) =ᵐ[volume] cut n :=
    (memLp_one_iff_integrable.mpr (hc n)).coeFn_toLp
  have appr (n : ℕ) : ∃ v : T, dist (u n) v.val < 1 / ((n:ℝ)+1) := by
    obtain ⟨v,hv,q⟩ := td.exists_dist_lt (u n) (show 0 < 1/((n:ℝ)+1) by positivity)
    exact ⟨⟨v,hv⟩,q⟩
  choose v hv using appr
  let w := fun n => u n - (v n).val
  have zero : Tendsto w atTop (𝓝 (0 : Q)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      simpa only [w,← dist_eq_norm_sub] using (hv n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj,lim⟩ := (tendstoInMeasure_of_tendsto_Lp zero).exists_seq_tendsto_ae
  have eq (n : ℕ) : ∀ᵐ x ∂volume, w n x = cut n x - g (v n) x := by
    filter_upwards [Lp.coeFn_sub (u n) (v n).val,ue n,ge (v n)] with x hx hy hz
    change (u n - (v n).val) x = _
    rw [hx,Pi.sub_apply,hy,hz]
  refine ⟨fun n => test (v (j n)),fun n => mem_range_self _,?_⟩
  have ze : ⇑(0 : Q) =ᵐ[volume] 0 := Lp.coeFn_zero ℝ 1 volume
  filter_upwards [nh,lim,ze,ae_all_iff.mpr eq] with x hx lx zx ex
  rw [zx,Pi.zero_apply] at lx
  have tend : Tendsto (fun n => g (v (j n)) x) atTop (𝓝 (a x)) := by
    have ha : Tendsto (fun n => a x - w (j n) x) atTop (𝓝 (a x)) := by
      simpa using (tendsto_const_nhds (x:=a x)).sub lx
    apply ha.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop).eventually
      (eventually_ge_atTop (max |x| (a x)))] with n hn
    have q : max |x| (a x) ≤ (j n : ℝ) := hn
    have kx : x ∈ K (j n) := abs_le.mp ((le_max_left _ _).trans q)
    rw [ex,show cut (j n) x = a x by
      unfold cut
      rw [indicator_of_mem kx,min_eq_left ((le_max_right _ _).trans q)],sub_sub_cancel]
  have ax : a x * a x = h x := Real.mul_self_sqrt hx
  simpa only [test,ax] using tend.mul tend

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.countable_controls
#print axioms Unified.JointTransport.Rigidity.countable_controls
