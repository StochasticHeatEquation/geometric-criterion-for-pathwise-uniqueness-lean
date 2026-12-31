import Unified.Theory09.BandReadLimit

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}


def movingLimit (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ M ∈ ({D.N ω,intensity a} : Set (Measure Point)),
    Tendsto (fun n => ∫ p in before (θ ω),
      |R (bandRead D μ X θ γ u f (j n) ω p.1) (bandTest a θ γ u f (j n) (ω,p)) -
       R (beforeMark X f ω p) (markField γ u f ω p)| ∂M) atTop (𝓝 0)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem moving_error (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hf : Gaussian.IsTest f) {R : ℝ → ℝ → ℝ} (hr : Continuous (Function.uncurry R))
    {C : ℝ} (hb : ∀ ω p y n, |y - beforeMark X f ω p| ≤ 1 →
      ‖R y (trunc (exhaustion a) Nat.cast (fun z => markField γ u f z.1 z.2) n (ω,p))‖ ≤
        C * (Stable.cost (markField γ u f ω p)).toReal) :
    movingLimit D μ X θ γ u f R := by
  obtain ⟨_,I,hi,_⟩ := S.equation _ hf
  obtain ⟨j,hj,hu⟩ := bandRead_ucp S hθ ht hf
  have hzero := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  refine ⟨j,hj,?_⟩
  filter_upwards [hu,bandRead_meas S hθ hf,S.paths.cadlag,cost_on_marks hi,hzero]
    with ω hw hm hx hc hz M hM
  let ν := M.restrict (before (θ ω))
  let w := fun p : Point => C * (Stable.cost (markField γ u f ω p)).toReal
  let Y := fun n (p : Point) =>
    R (bandRead D μ X θ γ u f (j n) ω p.1) (bandTest a θ γ u f (j n) (ω,p))
  let Z := fun p => R (beforeMark X f ω p) (markField γ u f ω p)
  have hiw : Integrable w ν := (hc _ M hM).integrable.const_mul C
  have hp : ∀ᵐ p ∂ν, 0 < p.1 ∧ p.1 ≤ θ ω := by
    have he : M {p : Point | p.1 = 0} = 0 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hM
      rcases hM with rfl|rfl
      · exact hz
      · exact time_fibre_null a 0
    filter_upwards [ae_restrict_mem (before_meas (θ ω)),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp he)] with p h h'
    exact ⟨lt_of_le_of_ne bot_le (Ne.symm h'),h⟩
  have hlim : ∀ᵐ p ∂ν, Tendsto (fun n => Y n p) atTop (𝓝 (Z p)) := by
    filter_upwards [hp] with p h
    have hy : Tendsto (fun n => bandRead D μ X θ γ u f (j n) ω p.1) atTop
        (𝓝 (beforeMark X f ω p)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
        (hw.mono fun n hn => by rw [Real.dist_eq]; exact hn p h.1 h.2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    have hv : Tendsto (fun n => bandTest a θ γ u f (j n) (ω,p)) atTop
        (𝓝 (markField γ u f ω p)) := by
      simp only [bandTest,closedBand_inclusive _ _ _ _ _ _ h.2]
      exact ((canonical hi.predictable a).lim (ω,p)).comp hj.tendsto_atTop
    exact (hr.tendsto _).comp (hy.prodMk_nhds hv)
  have hbound (p : Point) (h : 0 < p.1 ∧ p.1 ≤ θ ω) (n : ℕ)
      (hn : ∀ q : Point, 0 < q.1 → q.1 ≤ θ ω →
        |bandRead D μ X θ γ u f (j n) ω q.1 - beforeMark X f ω q| ≤ (1/2:ℝ)^n) :
      ‖Y n p‖ ≤ w p := by
    simp only [Y,bandTest,closedBand_inclusive _ _ _ _ _ _ h.2]
    exact hb ω p _ _ ((hn p h.1 h.2).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have hZ : Measurable Z := hr.measurable.comp ((beforeMark_meas hx hf).prodMk
    (markField_measurable S.paths.predictable γ hf.1.continuous.measurable ω))
  change Tendsto (fun n => ∫ p, |Y n p - Z p| ∂ν) atTop (𝓝 0)
  have h0 : (0:ℝ) = ∫ _ : Point, (0:ℝ) ∂ν := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hiw.add hiw) ?_
  · refine .of_forall fun n => ?_
    have hY : Measurable (Y n) := hr.measurable.comp (((hm _).comp measurable_fst).prodMk
      ((bandTest_simple S hθ hf _).pred.measurable.comp measurable_prodMk_left))
    exact (continuous_abs.measurable.comp (hY.sub hZ)).aestronglyMeasurable
  · filter_upwards [hw] with n hn
    filter_upwards [hp,hlim] with p h hl
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le ..).trans (add_le_add (hbound p h n hn)
      (le_of_tendsto hl.norm (hw.mono (hbound p h))))
  · filter_upwards [hlim] with p h
    simpa using (h.sub_const (Z p)).abs

theorem exp_moving (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hf : Gaussian.IsTest f) (hn : ∀ x, 0 ≤ f x) :
    movingLimit D μ X θ γ u f expError := by
  refine moving_error S hθ ht hf (C := Real.exp 1)
    (by unfold Function.uncurry expError psi; fun_prop) ?_
  intro ω p y n h
  have hy : 0 ≤ beforeMark X f ω p := integral_nonneg hn
  have he := (psi_cost (approx_nonneg a (mark_pos γ u hn) n (ω,p))).trans
    (cost_mon ((canonical (markField_predictable S.paths.predictable γ
      hf.1.continuous.measurable) a).dom n (ω,p)))
  rw [expError,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1]))
    (by simpa only [toReal_eNorm] using ENNReal.toReal_mono (cost_finite _) he)
    (norm_nonneg _) (Real.exp_pos _).le

theorem smooth_moving (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hf : Gaussian.IsTest f) {φ d d₂ : ℝ → ℝ} {B : ℝ}
    (hd : ∀ x, HasDerivAt φ (d x) x) (h₂ : ∀ x, HasDerivAt d (d₂ x) x)
    (hb : ∀ x, ‖d x‖ ≤ B) (hc : ∀ x, ‖d₂ x‖ ≤ B) :
    movingLimit D μ X θ γ u f (secondError φ d) := by
  have hφ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hδ := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have hB := (norm_nonneg _).trans (hb 0)
  refine moving_error S hθ ht hf (C := 2*B)
    (by unfold Function.uncurry secondError; fun_prop) ?_
  intro ω p y n _
  exact (smooth_cost hd h₂ hb hc _ _).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (cost_finite _) (cost_mon ((canonical (markField_predictable
      S.paths.predictable γ hf.1.continuous.measurable) a).dom n (ω,p)))) (by positivity))

end Unified.Theory09
