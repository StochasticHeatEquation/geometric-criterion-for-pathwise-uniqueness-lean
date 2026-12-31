import G19ScaleWindows
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem unit_le (un : UnitWeights F a.val r s) (t : ℝ≥0) (w : Ω) (x : ℝ) :
    r t w x ∈ Icc 0 1 ∧ s t w x ∈ Icc 0 1 := by
  obtain ⟨hr,hs,he⟩ := un.2.2 t w x
  refine ⟨⟨hr,?_⟩,hs,?_⟩
  · by_contra! h
    exact h.not_ge ((Real.self_le_rpow_of_one_le h.le a.property.1.le).trans
      ((le_add_of_nonneg_right (Real.rpow_nonneg hs _)).trans_eq he))
  by_contra! h
  exact h.not_ge ((Real.self_le_rpow_of_one_le h.le a.property.1.le).trans
    ((le_add_of_nonneg_left (Real.rpow_nonneg hr _)).trans_eq he))

theorem mix_spent (un : UnitWeights F a.val r s)
    {g : Ω × Point → ℝ} (pg : MarkedPredictable F g)
    (gz : ∀ w t x, g (w,t,x,0) = 0) (w : Ω) (t : ℝ≥0) :
    spent a g w t = spent a (shrinkMark r g) w t + spent a (shrinkMark s g) w t := by
  let A := {q : Point | q.1 ≤ t}
  have ma : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  let b := fun q => cost (g (w,q))
  have mb : Measurable b := cost_cont.measurable.comp
    (pg.measurable.comp (measurable_const.prodMk measurable_id))
  have hz (u x) : A.indicator b (u,x,0) = 0 := by
    by_cases h : (u,x,(0:ℝ)) ∈ A <;> simp [h,b,gz]
  unfold spent
  rw [← lintegral_indicator ma,← lintegral_indicator ma,← lintegral_indicator ma]
  exact (mix_intensity un w (mb.indicator ma) hz).symm

theorem mix_cost (un : UnitWeights F a.val r s)
    {g : Ω × Point → ℝ} (pg : MarkedPredictable F g)
    (gz : ∀ w t x, g (w,t,x,0) = 0)
    (lr : LocalCost a P (shrinkMark r g)) (ls : LocalCost a P (shrinkMark s g)) :
    LocalCost a P g := by
  intro t
  filter_upwards [lr t,ls t] with w hw hw'
  rw [mix_spent un pg gz]
  exact ENNReal.add_lt_top.mpr ⟨hw,hw'⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.unit_le
#print axioms SHEUnified.Group19.Triangle.unit_le
#check @SHEUnified.Group19.Triangle.mix_spent
#print axioms SHEUnified.Group19.Triangle.mix_spent
#check @SHEUnified.Group19.Triangle.mix_cost
#print axioms SHEUnified.Group19.Triangle.mix_cost

