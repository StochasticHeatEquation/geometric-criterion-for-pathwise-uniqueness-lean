import Unified.Local18.JumpFour
import Unified.Local18.ZeroBoundary
import Unified.Local18.BandUpper
import Unified.Local17.HeatDescent

/-! Positive terminal lag for the power laws. The trajectory is frozen at
one. No statement about the singular endpoint of a moving pole is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.HeatStart Unified.Shift Unified.Local17
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}
    {h k γ B α : ℝ} {K : Physical.Law}

theorem positive_lag_trace (ad : Adapted F X) (initial : ∀ᵐ ω ∂P, X 0 ω = μ)
    (paths : Jumps.Full P X) (hh : 1 < h) (k x : ℝ) :
    Bands.heatTrace P F μ X h k x 1 := by
  let H (t : ℝ≥0) (w : Ω) :=
    Bands.heatRead h k (h - (min t 1 : ℝ≥0)) x (X (min t 1) w)
  have eq (t : ℝ≥0) (ht : t ≤ 1) (w : Ω) :
      H t w = h ^ (-k) * Jumps.backward (fun s => X s w) h x t := by
    unfold H
    rw [min_eq_left ht]
    rfl
  have pole (t : ℝ≥0) (ht : t ≤ 1) : (t:ℝ) < h :=
    lt_of_le_of_lt (by exact_mod_cast ht) hh
  refine ⟨H,?_,?_,fun t ht => ae_of_all _ (eq t ht)⟩
  · intro t
    exact (Bands.heatReadMeas (sub_pos.mpr (pole _ (min_le_right t 1))) h k x).comp
      ((ad (min t 1)).mono (F.mono (min_le_left t 1)) le_rfl)
  obtain ⟨E,_,hne,good⟩ := paths
  have ae : ∀ᵐ w ∂P, w ∈ E := ae_iff.mpr hne
  filter_upwards [ae,initial] with w hw h0
  let Y := fun t => X t w
  have g : Jumps.Good Y := (good w hw).1
  have ph : 0 < h := zero_lt_one.trans hh
  have reg := g.2.2 h ph x
  refine ⟨?_,?_,?_⟩
  · intro t
    by_cases ht : t < 1
    · change Tendsto (fun s => H s w) (𝓝[>] t) (𝓝 (H t w))
      rw [eq t ht.le w]
      apply ((reg t (pole t ht.le)).1.tendsto.const_mul (h ^ (-k))).congr'
      filter_upwards [(gt_mem_nhds ht : ∀ᶠ s in 𝓝 t, s < 1).filter_mono nhdsWithin_le_nhds] with s hs
      exact (eq s hs.le w).symm
    · have ht' := le_of_not_gt ht
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have ts : t < s := hs
      simp only [H,min_eq_right ht',min_eq_right (ht'.trans ts.le)]
  · intro t ht c hc
    change H t w < c at hc
    by_cases ht0 : 0 < t
    · obtain ⟨el,le⟩ := (reg t (pole t ht)).2 ht0
      have lm := Jumps.moving (Y:=Y) x (pole t ht) nhdsWithin_le_nhds
        (g.1.tendsto_nhdsLT_leftLim t)
      have hc' : h ^ (-k) * evolve (Function.leftLim Y t) (h-t) x < c := by
        rw [← el]
        rw [eq t ht w] at hc
        exact (mul_le_mul_of_nonneg_left le (Real.rpow_pos_of_pos ph (-k)).le).trans_lt hc
      filter_upwards [(lm.const_mul (h ^ (-k))).eventually (gt_mem_nhds hc'),
        self_mem_nhdsWithin] with s hs hst
      rw [eq s ((show s < t from hst).le.trans ht) w]
      exact hs
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ht0 ((show 0 ≤ s from zero_le).trans_lt (show s < t from hs))).elim
  · simp [H,Bands.heatRead,h0]

/-- The constant is fixed before choosing the pole or the number of bands. -/
def allPositiveLags (Q : Measure FM) (μ : FM) (k x γ B : ℝ) : Prop :=
  ∀ h : ℝ, 1 < h → let z := h ^ (-k) * evolve μ h x;
    0 < z ∧ ∀ n : ℕ,
      Q.real {η | h ^ (-k) * evolve η (h - 1) x ≤ z / 2} ≤
        (B * (1 + z ^ γ) / (z / (4 * ((n : ℝ) + 1)))) ^ n

theorem positive_lag_law [IsProbabilityMeasure P]
    (ne : μ ≠ 0) (ad : Adapted F X) (initial : ∀ᵐ ω ∂P, X 0 ω = μ)
    (paths : Jumps.Full P X) (mean : Physical.heatProjection P F X)
    (tr : Bands.devTransition P F X k γ B) (hc : 0 ≤ B) (hg : 0 ≤ γ)
    {Q : Measure FM} (law : P.map (X 1) = Q) (x : ℝ) :
    allPositiveLags Q μ k x γ B ∧ bandAt Q μ k x γ B := by
  have descent (h : ℝ) (hh : 1 < h) :
      let z := h ^ (-k) * evolve μ h x;
      0 < z ∧ ∀ n : ℕ,
        P.real {ω | h ^ (-k) * evolve (X 1 ω) (h - 1) x ≤ z / 2} ≤
          (B * (1 + z ^ γ) / (z / (4 * ((n : ℝ) + 1)))) ^ n := by
    have ph := zero_lt_one.trans hh
    have hz : 0 < Bands.heatRead h k h x μ :=
      mul_pos (Real.rpow_pos_of_pos ph _) (positive_heat_state ne ph x)
    have ht := positive_lag_trace ad initial paths hh k x
    refine ⟨hz,fun n => ?_⟩
    simpa only [NNReal.coe_one,Bands.heatRead] using
      Bands.heatDescent ad mean tr hc hg zero_lt_one (by simpa using hh) ht hz n
  rw [← law]
  have mx : Measurable (X 1) := ad.measurable
  constructor
  · intro h hh z
    have m : Measurable (fun η : FM => h ^ (-k) * evolve η (h - 1) x) :=
      Bands.heatReadMeas (sub_pos.mpr hh) h k x
    refine ⟨(descent h hh).1,fun n => ?_⟩
    rw [map_measureReal_apply mx (measurableSet_le m measurable_const)]
    exact (descent h hh).2 n
  · exact band_of_law mx (fun h hh _ => (descent h hh).2)

theorem actual_band_exponents (actual : Physical.actualLaw.{v} K α γ) :
    0 ≤ γ ∧ γ < 1 := by
  rcases actual with ⟨hg,_⟩ | ⟨a,hg,_⟩
  · exact ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hg.1,hg.2⟩
  · exact ⟨(one_div_nonneg.mpr (zero_le_one.trans a.property.1.le)).trans hg.1,hg.2⟩

/-- The two branches use the original transition and one-time law of
the very solution witnessing existence at this start. -/
theorem actual_pointwise_bands (actual : Physical.actualLaw.{v} K α γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ μ : FM, μ ≠ 0 → ∀ x : ℝ,
      allPositiveLags (K 1 μ) μ (Physical.powerIndex α γ) x γ B ∧
      bandAt (K 1 μ) μ (Physical.powerIndex α γ) x γ B := by
  obtain ⟨B,hb,dev⟩ := Bands.actual_deviation actual
  have hg := (actual_band_exponents actual).1
  refine ⟨B,hb,?_⟩
  intro μ ne x
  rcases actual with ⟨_,rfl,rfl,ex⟩ | ⟨a,_,rfl,rfl,ex⟩
  · obtain ⟨Ω,m,P,pr,F,ir,ic,W,X,u,sol⟩ := ex μ ne
    exact positive_lag_law ne sol.paths.adapted sol.paths.initial
      (Jumps.gaussian_solution sol) (Physical.white_projection sol)
      (fun d => ⟨_,inferInstance,white_transition sol d,dev d⟩) hb hg
      (white_from_state (white_start_iff.mp sol).2 1) x
  · obtain ⟨Ω,m,P,pr,F,ir,ic,D,X,u,sol⟩ := ex μ ne
    exact positive_lag_law ne sol.paths.adapted sol.paths.initial
      (Jumps.stable_solution sol) (Physical.jump_projection sol)
      (fun d => ⟨_,inferInstance,jump_transition sol d,dev d⟩) hb hg
      (jump_from_state (jump_start_iff.mp sol).2 1) x

theorem actual_positive_bands (actual : Physical.actualLaw.{v} K α γ) :
    ∃ B : ℝ, 0 ≤ B ∧ positiveBands (K 1) (Physical.powerIndex α γ) γ B := by
  obtain ⟨B,hb,point⟩ := actual_pointwise_bands actual
  exact ⟨B,hb,fun μ ne => ae_of_all _ fun x => (point μ ne x).2⟩

/-- At a regular terminal marginal the limit uses a strict inequality.
Regularity is only needed for the start whose marginal is being tested. -/
theorem actual_half_height (actual : Physical.actualLaw.{v} K α γ) :
    ∃ B : ℝ, 0 ≤ B ∧ 0 < bandRate B ∧ ∀ μ : FM, μ ≠ 0 →
      (∀ᵐ η ∂K 1 μ, η ∈ regularMeasures) → ∀ x : ℝ,
      (K 1 μ).real {η | (readProfile η x : ℝ) < evolve μ 1 x / 2} ≤
        2 * Real.exp (-bandRate B * evolve μ 1 x ^ (1 - γ)) := by
  obtain ⟨B,hb,point⟩ := actual_pointwise_bands actual
  obtain ⟨hg,hg'⟩ := actual_band_exponents actual
  let _ : IsMarkovKernel (K 1) := Physical.atStart.markov (Physical.actual_states actual).1 1
  exact ⟨B,hb,bandRate_pos hb,fun μ ne reg x =>
    descent_of_bands hb hg hg' reg (point μ ne x).2⟩

end Unified.Local18

#check Unified.Local18.positive_lag_trace
#print axioms Unified.Local18.positive_lag_trace
#check Unified.Local18.allPositiveLags
#print axioms Unified.Local18.allPositiveLags
#check Unified.Local18.positive_lag_law
#print axioms Unified.Local18.positive_lag_law
#check Unified.Local18.actual_band_exponents
#print axioms Unified.Local18.actual_band_exponents
#check Unified.Local18.actual_pointwise_bands
#print axioms Unified.Local18.actual_pointwise_bands
#check Unified.Local18.actual_positive_bands
#print axioms Unified.Local18.actual_positive_bands
#check Unified.Local18.actual_half_height
#print axioms Unified.Local18.actual_half_height
#check Unified.Local17.Physical.actualLaw
#print axioms Unified.Local17.Physical.actualLaw
#check Unified.Local17.Physical.powerIndex
#print axioms Unified.Local17.Physical.powerIndex
#check Unified.Local17.Physical.white_projection
#print axioms Unified.Local17.Physical.white_projection
#check Unified.Local17.Physical.jump_projection
#print axioms Unified.Local17.Physical.jump_projection
#check Unified.Local17.Bands.heatTrace
#print axioms Unified.Local17.Bands.heatTrace
#check Unified.Local17.Bands.devTransition
#print axioms Unified.Local17.Bands.devTransition
#check Unified.Local17.Bands.actual_deviation
#print axioms Unified.Local17.Bands.actual_deviation
#check Unified.Local17.Bands.heatDescent
#print axioms Unified.Local17.Bands.heatDescent
#check Unified.Local18.Jumps.gaussian_solution
#print axioms Unified.Local18.Jumps.gaussian_solution
#check Unified.Local18.Jumps.stable_solution
#print axioms Unified.Local18.Jumps.stable_solution
#check Unified.Local18.Jumps.moving
#print axioms Unified.Local18.Jumps.moving
#check Unified.Local18.positive_heat_state
#print axioms Unified.Local18.positive_heat_state
#check Unified.Local18.bandAt
#print axioms Unified.Local18.bandAt
#check Unified.Local18.band_of_law
#print axioms Unified.Local18.band_of_law
#check Unified.Local18.positiveBands
#print axioms Unified.Local18.positiveBands
#check Unified.Local18.descent_of_bands
#print axioms Unified.Local18.descent_of_bands
#check Unified.Shift.white_transition
#print axioms Unified.Shift.white_transition
#check Unified.Shift.jump_transition
#print axioms Unified.Shift.jump_transition
#check Unified.Shift.white_from_state
#print axioms Unified.Shift.white_from_state
#check Unified.Shift.jump_from_state
#print axioms Unified.Shift.jump_from_state
#check Unified.Local17.Physical.atStart.markov
#print axioms Unified.Local17.Physical.atStart.markov
#check Unified.Local17.Physical.actual_states
#print axioms Unified.Local17.Physical.actual_states
#check Unified.Local18.bandRate_pos
#print axioms Unified.Local18.bandRate_pos
