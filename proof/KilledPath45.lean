import Unified.LinearInputs16.KilledSemigroup
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.LinearInputs16
open Unified.Theory07.Killing (Wiener Wiener_brownian)

variable (V : Window) {s t r : ℝ≥0} {φ : ℝ → ℝ} {B : ℝ}

abbrev killedRow45 (d : ℝ≥0) : Kernel ℝ ℝ :=
  (V.trans Wiener).comap (fun x => ((d : ℝ),x)) (measurable_const.prodMk measurable_id)

theorem killed_comp45 (a b : ℝ≥0) :
    V.killedRow45 b ∘ₖ V.killedRow45 a = V.killedRow45 (a + b) := by
  ext x A hA
  rw [Kernel.comp_apply' _ _ x hA]
  exact (canonical_trans_semigroup V a b x hA).symm

theorem killed_zero45 (x : ℝ) (hφ : Measurable φ) :
    (∫ y, φ y ∂V.killedRow45 0 x) = V.V.indicator φ x := by
  let q : Lag := (0,x)
  change (∫ y, φ y ∂(Wiener.restrict (V.live q)).map (endpoint q)) = _
  rw [integral_map (eval_meas q).aemeasurable hφ.aestronglyMeasurable,
    ← integral_indicator (V.live_meas q)]
  have he : (V.live q).indicator (fun w => φ (endpoint q w)) =ᵐ[Wiener]
      (fun _ => V.V.indicator φ x) := by
    filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
    change w 0 = 0 at hw
    have h : w ∈ V.live q ↔ x ∈ V.V := by
      rw [V.live_iff]
      simp [q,hw]
    by_cases hx : x ∈ V.V
    · rw [indicator_of_mem (h.mpr hx),indicator_of_mem hx]
      simp [endpoint,q,hw]
    rw [indicator_of_notMem (mt h.mp hx),indicator_of_notMem hx]
  rw [integral_congr_ae he]
  simp

theorem killed_read45 (hst : s ≤ t) (x : ℝ) (hφ : Measurable φ) :
    V.test Wiener t φ (s,x) = ∫ y, φ y ∂V.killedRow45 (t-s) x := by
  rcases hst.eq_or_lt with e|lt
  · subst s
    rw [tsub_self,V.killed_zero45 x hφ]
    simp [test]
  simp only [test,ite_eq_right lt.ne,ite_eq_left lt,lag,killedRow45,Kernel.comap_apply,
    NNReal.coe_sub hst]

theorem killed_comp_test45 (hrs : r ≤ s) (hst : s ≤ t) (x : ℝ) (hφ : Measurable φ)
    (hB : ∀ x, ‖φ x‖ ≤ B) :
    V.test Wiener s (fun y => V.test Wiener t φ (s,y)) (r,x) =
      V.test Wiener t φ (r,x) := by
  rw [V.killed_read45 (φ := fun y => V.test Wiener t φ (s,y)) hrs x
      ((V.test_meas Wiener t hφ).comp (measurable_prodMk_left (x := s))),
    V.killed_read45 (hrs.trans hst) x hφ]
  have e : V.killedRow45 (t-s) ∘ₖ V.killedRow45 (s-r) = V.killedRow45 (t-r) := by
    rw [V.killed_comp45,add_comm,tsub_add_tsub_cancel hst hrs]
  have hi : Integrable φ ((V.killedRow45 (t-s) ∘ₖ V.killedRow45 (s-r)) x) := by
    rw [e]
    exact (integrable_const B).mono' hφ.aestronglyMeasurable (ae_of_all _ hB)
  rw [← e,Kernel.integral_comp hi]
  exact integral_congr_ae (ae_of_all _ fun y => V.killed_read45 hst y hφ)

theorem killed_outside45 (t : ℝ≥0) (φ : ℝ → ℝ) {p : ℝ≥0 × ℝ} (hx : p.2 ∉ V.V) :
    V.test Wiener t φ p = 0 := by
  unfold test
  split
  · exact indicator_of_notMem hx _
  split
  · have hzero : V.trans Wiener (lag p t) = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [V.trans_eval Wiener _ MeasurableSet.univ,preimage_univ,univ_inter]
      have he : ∀ᵐ w ∂Wiener, w ∉ V.live (lag p t) := by
        filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw h
        change w 0 = 0 at hw
        have e := ((V.live_iff (lag p t) w).mp h 0 bot_le)
        exact hx (by simpa [lag,hw] using e)
      simpa using ae_iff.mp he
    rw [hzero,integral_zero_measure]
  rfl

theorem killed_pos45 (t : ℝ≥0) (hφ : ∀ x, 0 ≤ φ x) (p : ℝ≥0 × ℝ) :
    0 ≤ V.test Wiener t φ p := by
  unfold test
  split
  · exact indicator_nonneg (fun x _ => hφ x) _
  split
  · exact integral_nonneg hφ
  exact le_rfl

theorem killed_one45 (hst : s ≤ t) (x : ℝ) :
    V.test Wiener t (fun _ => (1:ℝ)) (s,x) =
      Wiener.real (V.live (((t-s : ℝ≥0) : ℝ),x)) := by
  rw [V.killed_read45 hst x measurable_const,integral_const,smul_eq_mul,mul_one]
  change (V.trans Wiener (((t-s : ℝ≥0) : ℝ),x)).real univ = _
  rw [Measure.real,V.trans_eval Wiener _ MeasurableSet.univ,preimage_univ,univ_inter]
  rfl

/-- At the left endpoint of a slab every starting point in the active open
set survives small positive times with probability tending to one. -/
theorem killed_short45 (s : ℝ≥0) {x : ℝ} (hx : x ∈ V.V) :
    Tendsto (fun t => V.test Wiener t (fun _ => (1:ℝ)) (s,x)) (𝓝[≥] s) (𝓝 1) := by
  let f := fun t : ℝ≥0 => (V.live (((t-s:ℝ≥0) : ℝ),x)).indicator
    (fun _ => (1:ℝ))
  have lim : Tendsto (fun t => ∫ w, f t w ∂Wiener) (𝓝[≥] s)
      (𝓝 (∫ _ : Traj, (1:ℝ) ∂Wiener)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Eventually.of_forall fun t => (measurable_const.indicator
        (V.live_meas (((t-s:ℝ≥0) : ℝ),x))).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun w => ?_) (integrable_const _) ?_
    · simp only [f,indicator]
      split <;> simp
    filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
    change w 0 = 0 at hw
    have h0 : (((((s-s : ℝ≥0) : ℝ),x) : Lag),w) ∈ survives V.V := by
      simp [survives,hw,hx]
    have hp : Continuous (fun t : ℝ≥0 => ((((t-s:ℝ≥0) : ℝ),x),w)) := by fun_prop
    have ev : ∀ᶠ t in 𝓝[≥] s, ((((t-s:ℝ≥0) : ℝ),x),w) ∈ survives V.V :=
      (hp.continuousWithinAt : ContinuousWithinAt _ (Ici s) s)
        ((survives_open V.opened).mem_nhds h0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ev] with t ht
    exact (indicator_of_mem (show w ∈ V.live (((t-s:ℝ≥0) : ℝ),x) from ht) (fun _ => (1:ℝ))).symm
  simp only [integral_const,probReal_univ,one_smul] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [V.killed_one45 (show s ≤ t from ht)]
  exact integral_indicator_one (V.live_meas _)

end Unified.Theory10.Window
