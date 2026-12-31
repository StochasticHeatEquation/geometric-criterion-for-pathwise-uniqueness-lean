import DotStopSlice

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

theorem rate_meas (sol : SchemePath D r.scheme γ μ X a)
    (K e R δ : ℝ) (T : ℝ≥0) (n : ℕ) :
    AEStronglyMeasurable (Function.uncurry (stoppedRate r γ K e R δ T X a (cut a T n)))
      (((volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ))).prod P) := by
  have hp := (scheme_data sol).predictable
  let τ := cut a T n
  let t := fun p : ℝ × Ω => ((T:ℝ)+δ-p.1).toNNReal
  let u := atDensity a T δ
  let Q := fun p : ℝ × Ω => ∫ x, u p x * V K e R ((T:ℝ)+δ-t p) x
  let Z := fun p : ℝ × Ω => ∫ x, drift r.D r.ξ α γ K e R p.1 (u p) x
  let Y := fun p : ℝ × Ω => if t p ≤ τ p.2 then Real.exp (-Q p) * Z p else 0
  have mt : Measurable t := by unfold t; fun_prop
  have mu : Measurable (fun p : (ℝ × Ω) × ℝ => u p.1 p.2) := density_meas hp T δ
  have mv : Measurable (fun p : (ℝ × Ω) × ℝ => V K e R p.1.1 p.2) := by
    unfold V square
    fun_prop
  have mv' : Measurable (fun p : (ℝ × Ω) × ℝ => V K e R ((T:ℝ)+δ-t p.1) p.2) := by
    unfold V square
    fun_prop
  have mq : Measurable Q :=
    ((mu.mul mv').stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have ms : Measurable (side R) :=
    measurable_const.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
  have mh : Measurable (fun p : (ℝ × Ω) × ℝ => heat K e R p.1.1 p.2) := by
    unfold heat square
    fun_prop
  have ma : Measurable (fun p : (ℝ × Ω) × ℝ => active r.D r.ξ γ p.2 (u p.1 p.2)) := by
    have ha : MeasurableSet ((fun p : (ℝ × Ω) × ℝ => p.2) ⁻¹' r.D) :=
      measurable_snd r.interval.measurableSet
    have eq : (fun p : (ℝ × Ω) × ℝ => active r.D r.ξ γ p.2 (u p.1 p.2)) =
        (Prod.snd ⁻¹' r.D).indicator
          (fun p => (max (u p.1 p.2) 0 + r.ξ)^γ - r.ξ^γ) := by
      ext p
      by_cases h : p.2 ∈ r.D <;> simp [active,h]
    rw [eq]
    exact Measurable.indicator (by fun_prop) ha
  have mz : Measurable Z :=
    (((mu.mul mh).add ((ma.pow_const α).mul (mv.pow_const α))).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have my : Measurable Y :=
    Measurable.ite (measurableSet_le mt ((cut_meas hp T n).comp measurable_snd))
      (mq.neg.exp.mul mz) measurable_const
  refine my.aestronglyMeasurable.congr ?_
  filter_upwards [actual_slice sol T δ] with p hx
  change Y p = stoppedRate r γ K e R δ T X a (cut a T n) p.1 p.2
  unfold Y stoppedRate
  dsimp only
  change (if t p ≤ τ p.2 then _ else _) = (if t p ≤ τ p.2 then _ else _)
  split
  · rename_i h
    unfold Unified.Laplace30.Coarse.stoppedValue
    dsimp only
    rw [min_eq_left h,density_value hp _ _ hx]
    rfl
  · rfl

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
