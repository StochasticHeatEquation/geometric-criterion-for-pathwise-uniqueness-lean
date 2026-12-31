import Unified.Local16.StrongJointActual
import Mathlib.MeasureTheory.Function.FactorsThrough

/- Recover the old padded Gaussian code from the normalized full array.
The time translation below has no rationality restriction on its origin. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

open Couple Group17.StableArray
open G23.JointLaw (whiteRecord white_meas white_unscale WhiteData cell)

variable (W : WhiteNoise P F)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_empty (A : NoiseSet) (h : A.carrier = ∅) : W.value A =ᵐ[P] 0 := by
  have hz : WhiteCode.obs W A = 0 := norm_eq_zero.mp (by rw [WhiteCode.norm_obs,h]; simp)
  have he : ⇑(WhiteCode.obs W A) =ᵐ[P] W.value A := (W.secondMoment A).1.coeFn_toLp
  rw [hz] at he
  exact he.symm.trans (Lp.coeFn_zero ℝ 2 P)

omit m in
theorem clipped (s : ℚ) : ((max s 0:ℚ):ℝ).toNNReal = (s:ℝ).toNNReal := by
  apply NNReal.eq
  simp [Real.coe_toNNReal]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_read_one (i : WhiteIndex) :
    ∃ g : WhiteData → ℝ, Measurable g ∧ (fun w => whiteCode W w i) =ᵐ[P] g ∘ whiteRecord W := by
  rcases i with ⟨s,t,x,y⟩
  by_cases h : max s 0 < max t 0 ∧ x < y
  · let i : Sheet .all := ⟨((max s 0,max t 0),(x,y)),
      le_max_right _ _,h.1,h.2,subset_univ _⟩
    refine ⟨fun a => a i / Real.sqrt 2,(measurable_pi_apply i).div_const _,?_⟩
    filter_upwards with w
    change W.value (whiteRect (s,t,x,y)) w = whiteRecord W w i / Real.sqrt 2
    rw [white_unscale]
    have ha : startQ i.val = (s:ℝ).toNNReal := clipped s
    have hb : stopQ i.val = (t:ℝ).toNNReal := clipped t
    rw [ha,hb]
    rfl
  · refine ⟨fun _ => 0,measurable_const,white_empty W (whiteRect (s,t,x,y)) ?_⟩
    apply eq_empty_of_forall_notMem
    intro p hp
    have ht : max (s:ℝ) 0 < max (t:ℝ) 0 := by
      simpa [Real.coe_toNNReal] using
        (show ((s:ℝ).toNNReal:ℝ) < ((t:ℝ).toNNReal:ℝ) from hp.1.1.trans_le hp.1.2)
    have hx : (x:ℝ) < (y:ℝ) := hp.2.1.trans_le hp.2.2
    exact h ⟨by exact_mod_cast ht,by exact_mod_cast hx⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_read :
    ∃ g : WhiteData → (WhiteIndex → ℝ), Measurable g ∧
      whiteCode W =ᵐ[P] g ∘ whiteRecord W := by
  choose g hg he using white_read_one W
  exact ⟨fun a i => g i a,measurable_pi_iff.mpr hg,
    (ae_all_iff.mpr he).mono fun _ h => funext h⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_full {k : (WhiteIndex → ℝ) → Couple.Trajectory}
    (hx : Realizes P X (whiteCode W) k) :
    ∃ f : WhiteData → Couple.Trajectory, Realizes P X (whiteRecord W) f := by
  obtain ⟨g,hg,he⟩ := white_read W
  refine ⟨k ∘ g,hx.measurable.comp hg,fun _ => hx.cadlag _,?_⟩
  filter_upwards [he,hx.agrees] with w h h' using h'.trans (congrArg k h)

def futureWhite (r : ℝ≥0) (ω : Ω) : WhiteData :=
  fun i => Gaussian.driver W ((cell i).rectangle (r + startQ i.val) (r + stopQ i.val)) ω

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_future (r : ℝ≥0) :
    Measurable (futureWhite W r) ∧
    ∃ g : WhiteData → WhiteData, Measurable g ∧
      futureWhite W r =ᵐ[P] g ∘ whiteRecord W := by
  let A (i : Sheet .all) := (cell i).rectangle (r + startQ i.val) (r + stopQ i.val)
  refine ⟨measurable_pi_iff.mpr fun i => (W.measurable (A i)).const_mul (Real.sqrt 2),?_⟩
  obtain ⟨g,hg,he⟩ := white_read W
  have h (i : Sheet .all) : ∃ f : (WhiteIndex → ℝ) → ℝ, Measurable f ∧
      W.value (A i) =ᵐ[P] f ∘ whiteCode W := by
    have hv := whiteCode_value W (A i)
    obtain ⟨f,hf,ef⟩ := hv.stronglyMeasurable_mk.exists_eq_measurable_comp
    exact ⟨f,hf.measurable,hv.ae_eq_mk.trans (EventuallyEq.of_eq ef)⟩
  choose k hk ek using h
  refine ⟨fun a i => Real.sqrt 2 * k i (g a),measurable_pi_iff.mpr fun i =>
    ((hk i).comp hg).const_mul _,?_⟩
  filter_upwards [he,ae_all_iff.mpr ek] with w hw hw'
  exact funext fun i => congrArg (Real.sqrt 2 * ·)
    ((hw' i).trans (congrArg (k i) hw))

end Unified.Local16.Strong
