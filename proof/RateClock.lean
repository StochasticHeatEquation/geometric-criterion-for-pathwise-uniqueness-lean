import RateIdentification

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

structure RatePast (F : Filtration ℝ≥0 m) (p : ℝ → Ω → ℝ) : Prop where
  joint : Measurable (Function.uncurry p)
  past : ∀ t : ℝ, 0 ≤ t → Measurable[(inferInstance : MeasurableSpace ℝ).prod (F t.toNNReal)]
      (fun z : ℝ × Ω => p (min z.1 t) z.2)

theorem weight_joint (hp : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (weightedRate p)) := by
  let U := {z : (ℝ × Ω) × ℝ | 0 < z.2 ∧ z.2 ≤ z.1.1}
  have hu : MeasurableSet U := (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have hi := ((hp.comp (measurable_snd.prodMk measurable_fst.snd)).indicator hu).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have hq : Measurable (fun z : ℝ × Ω => ∫ u in Ioc 0 z.1, p u z.2) := by
    convert hi.measurable using 1
    funext z
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  exact (Real.measurable_exp.comp hq).mul hp

theorem killed_joint {τ : Ω → ℝ} (hp : Measurable (Function.uncurry p)) (hm : Measurable τ) :
    Measurable (Function.uncurry (killedRate p τ)) :=
  hp.indicator (measurableSet_le measurable_fst (hm.comp measurable_snd))

theorem physical_stop {τ : Ω → ℝ≥0}
    (hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Measurable (fun ω => (τ ω : ℝ)) ∧
    ∀ t : ℝ≥0, Measurable[F t] (fun ω => ((min (τ ω) t : ℝ≥0) : ℝ)) := by
  have hle (i : ℝ≥0) : MeasurableSet[F i] {ω | τ ω ≤ i} := by
    rw [show {ω | τ ω ≤ i} = {ω | (τ ω : WithTop ℝ≥0) ≤ ↑i} from
      by ext ω; exact ⟨fun hh => WithTop.coe_le_coe.mpr hh,fun hh => WithTop.coe_le_coe.mp hh⟩]
    exact hs.measurableSet_le i
  refine ⟨NNReal.continuous_coe.measurable.comp (show Measurable τ from ?_),fun t =>
    NNReal.continuous_coe.measurable.comp (show Measurable[F t] (fun ω => min (τ ω) t) from ?_)⟩
  · refine measurable_of_Iic fun i => ?_
    change MeasurableSet {ω | τ ω ≤ i}
    exact F.le i _ (hle i)
  · refine measurable_of_Iic fun i => ?_
    change MeasurableSet[F t] {ω | min (τ ω) t ≤ i}
    by_cases hi : t ≤ i
    · simp [min_le_iff, hi]
    · simpa only [min_le_iff, or_iff_left hi] using F.mono (le_of_not_ge hi) _ (hle i)

omit m in
theorem killed_charge (p : ℝ → Ω → ℝ) (τ : Ω → ℝ) (t : ℝ) (ω : Ω) :
    (∫ u in Ioc 0 t, killedRate p τ u ω) = ∫ u in Ioc 0 (min t (τ ω)), p u ω := by
  change (∫ u in Ioc 0 t, (Iic (τ ω)).indicator (fun v => p v ω) u) = _
  rw [setIntegral_indicator measurableSet_Iic]
  rw [show Ioc 0 t ∩ Iic (τ ω) = Ioc 0 (min t (τ ω)) by
    ext u; simp]

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.weight_joint
#print axioms Unified.Theory13.DC30.weight_joint
#check Unified.Theory13.DC30.killed_joint
#print axioms Unified.Theory13.DC30.killed_joint
#check Unified.Theory13.DC30.physical_stop
#print axioms Unified.Theory13.DC30.physical_stop
#check Unified.Theory13.DC30.killed_charge
#print axioms Unified.Theory13.DC30.killed_charge
