import JointTransport.Core
import Unified.RenewDensity
import Mathlib.Probability.HasCondDistrib

/-! Positive rational one-time pair laws determine all one-time joint laws.
No joint distribution across two different delays is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open Unified.Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1600000

abbrev StatePair := FiniteMeasure ℝ × FiniteMeasure ℝ
abbrev TrackPair := Cad × Cad

def evalPair (t : ℝ≥0) (z : TrackPair) : StatePair := (z.1.val t,z.2.val t)

theorem evalPair_meas (t : ℝ≥0) : Measurable (evalPair t) :=
  ((measurable_pi_apply t).comp (measurable_subtypeVal.comp measurable_fst)).prodMk
    ((measurable_pi_apply t).comp (measurable_subtypeVal.comp measurable_snd))

theorem evalPair_joint : Measurable (Function.uncurry evalPair) := by
  have mx := Shift.joint_path (X := fun t z => (z : TrackPair).1.val t)
    (fun t => (evalPair_meas t).fst) (fun z => z.1.property)
  have my := Shift.joint_path (X := fun t z => (z : TrackPair).2.val t)
    (fun t => (evalPair_meas t).snd) (fun z => z.2.property)
  exact mx.prodMk my

def qtime (q : ℚ) := (q:ℝ).toNNReal

theorem positive_right (t : ℝ≥0) :
    ∃ q : ℕ → ℚ, (∀ n, 0 < q n) ∧ Tendsto (fun n => qtime (q n)) atTop (𝓝[>] t) := by
  have h (n : ℕ) : ∃ q : ℚ, (t:ℝ) < q ∧ (q:ℝ) < t+1/((n:ℝ)+1) :=
    exists_rat_btwn (by exact lt_add_of_pos_right _ (by positivity))
  choose q a b using h
  have c (n : ℕ) : (0:ℝ) < q n := t.coe_nonneg.trans_lt (a n)
  have ht : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (t:ℝ)) := by
    have lim := tendsto_const_nhds (x:=(t:ℝ)) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun n => (a n).le) (fun n => (b n).le)
  refine ⟨q,fun n => by exact_mod_cast c n,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · simpa only [qtime,Real.toNNReal_coe,Function.comp_def] using (show Continuous (fun y : ℝ => y.toNNReal) by fun_prop).continuousAt.tendsto.comp ht
  · filter_upwards with n
    change (t:ℝ) < (qtime (q n) : ℝ)
    rw [qtime,Real.coe_toNNReal _ (c n).le]
    exact a n

theorem right_pair_mean (P : Measure TrackPair) [IsFiniteMeasure P]
    (s t : ℝ≥0) {a : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝[>] t))
    (f : StatePair →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, f (evalPair (s+a n) z) ∂P) atTop
      (𝓝 (∫ z, f (evalPair (s+t) z) ∂P)) := by
  have had : Tendsto (fun n => s+a n) atTop (𝓝[>] (s+t)) := by
    obtain ⟨lo,gr⟩ := tendsto_nhdsWithin_iff.mp ha
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.add lo,?_⟩
    filter_upwards [gr] with n hn
    exact add_lt_add_right (show t < a n from hn) s
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (evalPair_meas _)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun z => f.norm_coe_le_norm _) ?_
  filter_upwards with z
  exact f.continuous.continuousAt.tendsto.comp
    (((z.1.property.isRightContinuous (s+t)).tendsto.comp had).prodMk_nhds
      ((z.2.property.isRightContinuous (s+t)).tendsto.comp had))

theorem rational_extension {P Q : Measure TrackPair} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {s : ℝ≥0} (h : ∀ q : ℚ, 0 < q →
      P.map (evalPair (s+qtime q)) = Q.map (evalPair (qtime q))) (t : ℝ≥0) :
    P.map (evalPair (s+t)) = Q.map (evalPair t) := by
  obtain ⟨q,qp,hq⟩ := positive_right t
  let A : FiniteMeasure StatePair := ⟨P.map (evalPair (s+t)),inferInstance⟩
  let B : FiniteMeasure StatePair := ⟨Q.map (evalPair t),inferInstance⟩
  suffices H : A = B from congrArg FiniteMeasure.toMeasure H
  let := Stamp.state_polish
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (FiniteMeasure ℝ)
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have ip := right_pair_mean P s t hq f
  have iq := right_pair_mean Q 0 t hq f
  simp only [zero_add] at iq
  have eq (n : ℕ) : (∫ z, f (evalPair (s+qtime (q n)) z) ∂P) =
      ∫ z, f (evalPair (qtime (q n)) z) ∂Q := by
    rw [← integral_map (evalPair_meas _).aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_map (evalPair_meas _).aemeasurable f.continuous.aestronglyMeasurable,
      h _ (qp n)]
  change (∫ y, f y ∂P.map (evalPair (s+t))) = ∫ y, f y ∂Q.map (evalPair t)
  rw [integral_map (evalPair_meas _).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (evalPair_meas _).aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (ip.congr eq) iq

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.evalPair_meas
#print axioms SHEUnified.Group11.Fibre.DF5.evalPair_meas
#check @SHEUnified.Group11.Fibre.DF5.evalPair_joint
#print axioms SHEUnified.Group11.Fibre.DF5.evalPair_joint
#check @SHEUnified.Group11.Fibre.DF5.positive_right
#print axioms SHEUnified.Group11.Fibre.DF5.positive_right
#check @SHEUnified.Group11.Fibre.DF5.right_pair_mean
#print axioms SHEUnified.Group11.Fibre.DF5.right_pair_mean
#check @SHEUnified.Group11.Fibre.DF5.rational_extension
#print axioms SHEUnified.Group11.Fibre.DF5.rational_extension
