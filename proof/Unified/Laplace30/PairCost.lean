import Unified.Laplace30.BothBorel

/-! The deterministic ordered-pair cost in the biased terminal estimate
is now a consequence of the ordinary heat laws and continuous correlation. -/

open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local18 Unified.Local18.Focus
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

local instance : BorelSpace State := Theory15.stateBorel

theorem mass_gap {μ η : State} (h : η.toMeasure ≤ μ.toMeasure) :
    mass μ - mass η = mass (variationState μ η) := by
  unfold mass
  conv_lhs =>
    lhs
    rw [ordered_sum h,measureReal_add_apply]
  exact add_sub_cancel_right _ _

theorem ordered_pair_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₀ ν : State} {X Y : Paths.Process Ω}
    (hx : HeatLaw P (μ₀ + ν) X) (hy : HeatLaw P μ₀ Y)
    (ord : ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, (Y t ω).toMeasure ≤ (X t ω).toMeasure)
    {T : ℝ≥0} (ht : 0 < T)
    (h : ContinuousCorrelation P (fun ω => variationState (X T ω) (Y T ω)) (Y T))
    {Q : Terminal} {J : State → State → Measure (State × State)}
    (hQ : Q μ₀ = P.map (Y T))
    (hJ : J μ₀ ν = P.map (fun ω => (X T ω,Y T ω)))
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    pairCost J f μ₀ ν ≤ mass ν * value Q f μ₀ := by
  have hX := (hx T ht).1
  have hY := (hy T ht).1
  have hZ := ordered_heat_law hx hy (by
    rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl) ord
  have he : variationState (μ₀+ν) μ₀ = ν := variation_of_sum (by
    rw [FiniteMeasure.toMeasure_add,add_comm])
  rw [he] at hZ
  have htst : Test (fun _ => 1) 1 := ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  have ho := both_borel (hZ T ht).1 hY
    (fun _ _ hg => (borel_mean hZ ht hg.measurable hg.nonneg hg.bound).1)
    h htst hf.obs_meas.neg.exp (fun _ => (Real.exp_pos _).le) hf.payoff_le
    (fun _ _ hle => hf.payoff_decreasing hle)
  have hm : (∫ ω, obs (fun _ => 1) (variationState (X T ω) (Y T ω)) ∂P) = mass ν := by
    have hh := (density_mean hZ ht htst.measurable htst.nonneg htst.bound).2
    simp only [mul_one] at hh
    exact hh.trans (HeatStart.mass ν (NNReal.coe_pos.mpr ht))
  rw [hm] at ho
  have mc : Measurable (fun p : State × State => (mass p.1 - mass p.2) * payoff f p.2) :=
    ((mass_cont.measurable.comp measurable_fst).sub
      (mass_cont.measurable.comp measurable_snd)).mul
      (hf.obs_meas.neg.exp.comp measurable_snd)
  have mp : Measurable (payoff f) := hf.obs_meas.neg.exp
  unfold pairCost value
  rw [hJ,hQ,integral_map (hX.prodMk hY).aemeasurable mc.aestronglyMeasurable,
    integral_map hY.aemeasurable mp.aestronglyMeasurable]
  refine le_of_eq_of_le (integral_congr_ae ?_) ho
  filter_upwards [ord T ht] with ω hω
  change (mass (X T ω) - mass (Y T ω)) * payoff f (Y T ω) =
    obs (fun _ => 1) (variationState (X T ω) (Y T ω)) * payoff f (Y T ω)
  rw [one_obs,mass_gap hω]

theorem heatLevel_meas {Ω : Type*} [G : MeasurableSpace Ω] {Y : Ω → State}
    (hY : Measurable Y) {h : ℝ} (hh : 0 < h) (k y : ℝ) :
    Measurable (fun ω => heatLevel y h k (Y ω)) := by
  have ht : Test (fun x => heatKernel h (y-x)) (Real.sqrt (2*Real.pi*h))⁻¹ := by
    refine ⟨((continuous_heatKernel hh).comp
        (continuous_const.sub continuous_id)).measurable,
      fun _ => (heatKernel_pos hh _).le,?_⟩
    intro x
    rw [heatKernel, if_pos hh]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  exact measurable_const.mul (ht.obs_meas.comp hY)

end Unified.Laplace30
