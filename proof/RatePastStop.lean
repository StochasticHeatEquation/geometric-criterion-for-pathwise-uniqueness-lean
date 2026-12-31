import RateClock

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

variable {τ : Ω → ℝ≥0}

theorem fixed_charge (hm : Measurable (Function.uncurry p)) (t : ℝ) :
    Measurable (fun ω => ∫ u in Ioc 0 t, p u ω) :=
  (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t))).measurable

theorem weight_known (hm : Measurable (Function.uncurry p)) {t : ℝ} :
    Measurable (weightedRate p t) :=
  by
    have ha : Measurable (fun ω : Ω => (t,ω)) := measurable_const.prodMk measurable_id
    have hh := (weight_joint hm).comp ha
    exact hh

theorem RatePast.at_stop (h : RatePast F p)
    (hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[F t.toNNReal] (weightedRate (killedRate p (fun ω => τ ω)) t) := by
  let g := fun (s : ℝ) ω => p (min s t) ω
  let b := fun ω => ((min (τ ω) t.toNNReal : ℝ≥0) : ℝ)
  let a := fun ω => (τ ω : ℝ)
  have hg := @killed_joint Ω (F t.toNNReal) g b (h.past t ht) ((physical_stop hs).2 t.toNNReal)
  have he (ω : Ω) (s : ℝ) (h : s ≤ t) : killedRate p a s ω = killedRate g b s ω := by
    simp only [killedRate,g,b,a,NNReal.coe_min,Real.coe_toNNReal t ht,
      min_eq_left h,le_min_iff,and_iff_left h]
  have eq : weightedRate (killedRate p a) t = weightedRate (killedRate g b) t := by
    funext ω
    unfold weightedRate
    rw [he ω _ le_rfl]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioc (fun s hst => he ω s hst.2)
  change Measurable[F t.toNNReal] (weightedRate (killedRate p a) t)
  rw [eq]
  exact @weight_known Ω (F t.toNNReal) _ hg t

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.fixed_charge
#print axioms Unified.Theory13.DC30.fixed_charge
#check Unified.Theory13.DC30.weight_known
#print axioms Unified.Theory13.DC30.weight_known
#check Unified.Theory13.DC30.RatePast.at_stop
#print axioms Unified.Theory13.DC30.RatePast.at_stop
