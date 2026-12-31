import Unified.Local18.BandDecay
import Unified.Local18.Drivers

/-!
Pass the positive-lag heatDescent bound to the terminal profile by
letting the pole decrease to one. This does not require identifying
a backward version at every point or using a common event over times.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def pole (k : ℝ) (j : ℕ) : ℝ := (1 + lag j) ^ (-k)

def poleRead (μ : FM) (k x : ℝ) (j : ℕ) : ℝ :=
  pole k j * evolve μ (1 + lag j) x

/-- Exact terminal-law form of the positive-pole bound with T = 1,
h = 1 + lag j. No estimate is requested at the singular pole. -/
def bandAt (P : Measure FM) (μ : FM) (k x γ C : ℝ) : Prop :=
  ∀ j : ℕ, let z := poleRead μ k x j; 0 < z → ∀ n : ℕ,
      P.real {η | pole k j * evolve η (lag j) x ≤ z/2} ≤
        (C * (1 + z ^ γ) / (z / (4 * ((n : ℝ) + 1)))) ^ n

/-- Push forward the T = 1 estimate from an arbitrary realization. -/
theorem band_of_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → FM}
    {μ : FM} {k x γ C : ℝ} (mx : Measurable X)
    (b : ∀ h : ℝ, 1 < h → let z := h ^ (-k) * evolve μ h x; 0 < z → ∀ n : ℕ,
      P.real {ω | h ^ (-k) * evolve (X ω) (h - 1) x ≤ z / 2} ≤
        (C * (1 + z ^ γ) / (z / (4 * ((n : ℝ) + 1)))) ^ n) :
    bandAt (P.map X) μ k x γ C := by
  intro j z hz n
  have m : Measurable (fun η : FM => pole k j * evolve η (lag j) x) :=
    measurable_const.mul (measurable_evolve (Y := @id FM) measurable_id (lag_mem j).1 x)
  rw [map_measureReal_apply mx (measurableSet_le m measurable_const)]
  have h := b (1 + lag j) (lt_add_of_pos_right 1 (lag_mem j).1) hz n
  rw [add_sub_cancel_left] at h
  exact h

theorem tendsto_pole (k : ℝ) : Tendsto (pole k) atTop (𝓝 1) := by
  have h : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t : Tendsto (fun j => 1 + lag j) atTop (𝓝 1) := by simpa using h.const_add 1
  have m := t.rpow_const (p := -k) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at m
  exact m

theorem pole_product (k x : ℝ) (F : ℝ × ℝ → ℝ) (hf : ContinuousAt F (1,x)) :
    Tendsto (fun j => pole k j * F (1 + lag j,x)) atTop (𝓝 (F (1,x))) := by
  have h : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t : Tendsto (fun j => 1 + lag j) atTop (𝓝 1) := by simpa using h.const_add 1
  have ts : Tendsto (fun j => (1 + lag j, x)) atTop (𝓝 ((1:ℝ),x)) :=
    t.prodMk_nhds tendsto_const_nhds
  simpa only [one_mul, Function.comp_def] using (tendsto_pole k).mul (hf.tendsto.comp ts)

theorem tendsto_poleRead (μ : FM) (k x : ℝ) :
    Tendsto (poleRead μ k x) atTop (𝓝 (evolve μ 1 x)) := by
  unfold poleRead
  exact pole_product k x (fun p => evolve μ p.1 p.2) (joint_continuous μ zero_lt_one x)

variable {P : Measure FM} [IsProbabilityMeasure P] {γ k x C : ℝ} {μ : FM}

theorem descent_of_bands (hc : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ < 1)
    (reg : ∀ᵐ η ∂P, η ∈ regularMeasures) (h : bandAt P μ k x γ C) :
    P.real {η | (readProfile η x : ℝ) < evolve μ 1 x / 2} ≤
      2 * Real.exp (-bandRate C * evolve μ 1 x ^ (1 - γ)) := by
  let W := evolve μ 1 x
  let A := {η : FM | (readProfile η x : ℝ) < W / 2}
  let B (z : ℝ) := 2 * Real.exp (-bandRate C * z ^ (1 - γ))
  change P.real A ≤ B W
  by_cases hw : 0 < W
  · let z := poleRead μ k x
    let E (j : ℕ) := {η : FM | pole k j * evolve η (lag j) x ≤ z j / 2}
    let f (j : ℕ) := (E j).indicator (fun _ => (1 : ℝ≥0∞))
    have ma : MeasurableSet A :=
      measurableSet_lt (profile_joint.comp (measurable_id.prodMk measurable_const)) measurable_const
    have me (j : ℕ) : MeasurableSet (E j) := measurableSet_le
      (measurable_const.mul (measurable_evolve (Y := @id FM) measurable_id (lag_mem j).1 x))
      measurable_const
    have mf (j : ℕ) : Measurable (f j) := measurable_const.indicator (me j)
    have tz : Tendsto z atTop (𝓝 W) := tendsto_poleRead μ k x
    have cb : Continuous B := continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_rpow_const (sub_pos.mpr hg').le)))
    have tb : Tendsto (fun j => ENNReal.ofReal (B (z j))) atTop (𝓝 (ENNReal.ofReal (B W))) :=
      ((ENNReal.continuous_ofReal.comp cb).tendsto _).comp tz
    apply ENNReal.toReal_le_of_le_ofReal (by unfold B; positivity)
    rw [show P A = ∫⁻ η, A.indicator (fun _ => (1 : ℝ≥0∞)) η ∂P by
      rw [lintegral_indicator ma, setLIntegral_const, one_mul]]
    refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) mf).trans ?_)
    · filter_upwards [reg] with η hr
      by_cases ha : η ∈ A
      · have tl : Tendsto (fun j => pole k j * evolve η (lag j) x) atTop
            (𝓝 (readProfile η x : ℝ)) := by
          simpa only [one_mul] using (tendsto_pole k).mul (trace_at_lags η hr x)
        have ev := tl.eventually_lt (tz.div_const 2) (show (readProfile η x : ℝ) < W/2 from ha)
        have t : Tendsto (fun j => f j η) atTop (𝓝 1) := by
          apply tendsto_const_nhds.congr'
          filter_upwards [ev] with j hj using
            (indicator_of_mem (show η ∈ E j from hj.le) (fun _ => (1 : ℝ≥0∞))).symm
        rw [indicator_of_mem ha]
        exact t.liminf_eq.ge
      simp [ha]
    refine le_trans (liminf_le_liminf ?_) tb.liminf_eq.le
    filter_upwards [tz.eventually (lt_mem_nhds hw)] with j hj
    have b : P.real (E j) ≤ B (z j) := band_decay hc hg hg' hj measureReal_le_one (h j hj)
    have e := ENNReal.ofReal_le_ofReal b
    rw [ofReal_measureReal] at e
    simpa only [f, lintegral_indicator (me j), setLIntegral_const, one_mul] using e
  have e : A = ∅ := by
    ext η
    exact iff_false_intro ((div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hw)
      (by norm_num : (0:ℝ) ≤ 2)).trans (readProfile η x).coe_nonneg).not_gt
  rw [e, measureReal_empty]
  unfold B
  positivity

end Unified.Local18
