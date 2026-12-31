import Unified.Gaussian

/-! Multiplication by T maps the predictable generators back to the
generators at time zero and at b / T, without completing the field. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}

def changed (F : Filtration ℝ≥0 m) (_hT : 0 < T) : Filtration ℝ≥0 m where
  seq t := F (T*t)
  mono' _ _ h := F.mono (mul_le_mul_of_nonneg_left h bot_le)
  le' t := F.le (T*t)

instance complete (hT : 0 < T) [F.IsComplete P] : (changed F hT).IsComplete P where
  measurableSet_of_null := fun _ h t => Filtration.IsComplete.measurableSet_of_null h (T*t)

instance right (hT : 0 < T) [F.IsRightContinuous] : (changed F hT).IsRightContinuous where
  RC := by
    intro t s hs
    change MeasurableSet[F (T*t)] s
    apply Filtration.IsRightContinuous.measurableSet
    rw [Filtration.rightCont_eq] at hs ⊢
    simp only [MeasurableSpace.measurableSet_iInf] at hs ⊢
    intro r hr
    have a : MeasurableSet[F (T*(r/T))] s := hs (r/T) ((lt_div_iff₀' hT).mpr hr)
    rwa [mul_div_cancel₀ _ hT.ne'] at a

theorem predictable (F : Filtration ℝ≥0 m) (hT : 0 < T) :
    Measurable[(changed F hT).predictable,F.predictable]
      (fun p : ℝ≥0 × Ω => (T*p.1,p.2)) := by
  rw [measurable_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    change MeasurableSet[(changed F hT).predictable]
      ((fun p : ℝ≥0 × Ω => (T*p.1,p.2)) ⁻¹' ({0} ×ˢ A))
    rw [show ((fun p : ℝ≥0 × Ω => (T*p.1,p.2)) ⁻¹' ({0} ×ˢ A)) = {0} ×ˢ A by
      ext p; simp [hT.ne']]
    apply measurableSet_predictable_singleton_bot_prod
    change MeasurableSet[F (T*0)] A
    rwa [mul_zero]
  · intro b A hA
    change MeasurableSet[(changed F hT).predictable]
      ((fun p : ℝ≥0 × Ω => (T*p.1,p.2)) ⁻¹' (Ioi b ×ˢ A))
    rw [show ((fun p : ℝ≥0 × Ω => (T*p.1,p.2)) ⁻¹' (Ioi b ×ˢ A)) = Ioi (b/T) ×ˢ A by
      ext p; simp [div_lt_iff₀' hT]]
    apply measurableSet_predictable_Ioi_prod
    change MeasurableSet[F (T*(b/T))] A
    rwa [mul_div_cancel₀ _ hT.ne']

def field (T : ℝ≥0) (k x : ℝ) (u : Paths.Field Ω) : Paths.Field Ω :=
  fun t w y => ((T:ℝ)^(-k)).toNNReal * u (T*t) w (x+Real.sqrt T*y)

theorem field_predictable (hT : 0 < T) (k x : ℝ) {u : Paths.Field Ω}
    (h : Paths.PredictableField F.predictable u) :
    Paths.PredictableField (changed F hT).predictable (field T k x u) := by
  have my : Measurable (fun y : ℝ => x+Real.sqrt T*y) := by fun_prop
  exact measurable_const.mul (h.comp ((predictable F hT).prodMap my))

omit m in
theorem field_coe (hT : 0 < T) (k x : ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (w : Ω) (y : ℝ) :
    (field T k x u t w y : ℝ) = (T:ℝ)^(-k) * (u (T*t) w (x+Real.sqrt T*y) : ℝ) := by
  rw [field,NNReal.coe_mul,Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_pos.mpr hT).le _)]

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.changed
#print axioms Unified.Local17.Zoom.changed
#check Unified.Local17.Zoom.complete
#print axioms Unified.Local17.Zoom.complete
#check Unified.Local17.Zoom.right
#print axioms Unified.Local17.Zoom.right
#check Unified.Local17.Zoom.predictable
#print axioms Unified.Local17.Zoom.predictable
#check Unified.Local17.Zoom.field
#print axioms Unified.Local17.Zoom.field
#check Unified.Local17.Zoom.field_predictable
#print axioms Unified.Local17.Zoom.field_predictable
#check Unified.Local17.Zoom.field_coe
#print axioms Unified.Local17.Zoom.field_coe
