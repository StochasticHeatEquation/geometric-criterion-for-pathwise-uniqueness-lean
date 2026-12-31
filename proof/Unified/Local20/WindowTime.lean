import Unified.Local20.WindowClock
import Unified.RenewMild

/-! Pull the actual predictable fields back along a stopped affine clock. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

def speed (F : Filtration ℝ≥0 m) (hh : 0 < h) : Filtration ℝ≥0 m where
  seq t := F (h*t)
  mono' := fun _ _ hst => F.mono (mul_le_mul_of_nonneg_left hst hh.le)
  le' := fun _ => F.le _

instance speed_complete [F.IsComplete P] (hh : 0 < h) : (speed F hh).IsComplete P :=
  ⟨fun _ hs t => Filtration.IsComplete.measurableSet_of_null (𝓕 := F) hs (h*t)⟩

instance speed_right [F.IsRightContinuous] (hh : 0 < h) : (speed F hh).IsRightContinuous := by
  constructor
  intro s
  rw [Filtration.rightCont_eq]
  intro A hA
  change MeasurableSet[F (h*s)] A
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr fun r =>
    MeasurableSpace.measurableSet_iInf.mpr fun hr => ?_
  have ht : s < r/h := (lt_div_iff₀ hh).mpr (by rwa [mul_comm])
  have ha := MeasurableSpace.measurableSet_iInf.mp
    (MeasurableSpace.measurableSet_iInf.mp hA (r/h)) ht
  change MeasurableSet[F (h*(r/h))] A at ha
  rwa [mul_div_cancel₀ _ hh.ne'] at ha

theorem speed_pred (F : Filtration ℝ≥0 m) (hh : 0 < h) :
    Measurable[(speed F hh).predictable,F.predictable]
      (fun p : ℝ≥0 × Ω => (h*p.1,p.2)) := by
  rw [measurable_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    change MeasurableSet[(speed F hh).predictable]
      ((fun p : ℝ≥0 × Ω => (h*p.1,p.2)) ⁻¹' ({0} ×ˢ A))
    have he : (fun p : ℝ≥0 × Ω => (h*p.1,p.2)) ⁻¹' ({0} ×ˢ A) = {0} ×ˢ A := by
      ext z
      simp [hh.ne']
    rw [he]
    apply measurableSet_predictable_singleton_bot_prod
    change MeasurableSet[F (h*0)] A
    rwa [mul_zero]
  intro b A hA
  change MeasurableSet[(speed F hh).predictable]
    ((fun p : ℝ≥0 × Ω => (h*p.1,p.2)) ⁻¹' (Ioi b ×ˢ A))
  have he : (fun p : ℝ≥0 × Ω => (h*p.1,p.2)) ⁻¹' (Ioi b ×ˢ A) = Ioi (b/h) ×ˢ A := by
    ext z
    simp only [mem_preimage,mem_prod,mem_Ioi,div_lt_iff₀ hh,mul_comm h]
  rw [he]
  apply measurableSet_predictable_Ioi_prod
  change MeasurableSet[F (h*(b/h))] A
  rwa [mul_div_cancel₀ _ hh.ne']

abbrev Stopped (F : Filtration ℝ≥0 m) (τ : Ω → ℝ≥0) :=
  IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))

abbrev unitF (hτ : Stopped F τ) (hh : 0 < h) := speed (Shift.filtration hτ) hh

theorem unit_zero (hτ : Stopped F τ) (hh : 0 < h) :
    unitF hτ hh 0 = hτ.measurableSpace := by
  change Shift.filtration hτ (h*0) = _
  rw [mul_zero,Shift.zero]

def zoom (u : Paths.Field Ω) (h : ℝ≥0) (k : ℝ) (τ : Ω → ℝ≥0) (x : ℝ) :=
  height u h k (fun ω => τ ω) x

omit m in
theorem zoom_read (u : Paths.Field Ω) (h : ℝ≥0) (k : ℝ) (τ : Ω → ℝ≥0) (x : ℝ)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    readField (zoom u h k τ x) t ω y =
      (h:ℝ) ^ (-k) * (u (τ ω + h*t) ω (x + Real.sqrt h*y) : ℝ) := by
  simp only [readField,zoom,height,val,coord,Prod.map_apply,← NNReal.coe_mul,← NNReal.coe_add,
    Real.toNNReal_coe]

theorem zoom_pred (hτ : Stopped F τ) (hh : 0 < h)
    (p : Paths.PredictableField F.predictable u) (k x : ℝ) :
    Tail.Pred (unitF hτ hh) (readField (zoom u h k τ x)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (unitF hτ hh).predictable
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ =>
      u (τ z.1.2+h*z.1.1) z.1.2 (x+Real.sqrt h*z.2)) :=
    Measurable.comp (Shift.field hτ p) (((speed_pred (Shift.filtration hτ) hh).comp
      measurable_fst).prodMk (measurable_const.add (measurable_const.mul measurable_snd)))
  unfold Tail.Pred
  simp_rw [zoom_read]
  exact measurable_const.mul (NNReal.continuous_coe.measurable.comp hm)

end Unified.Local20.Window

#check Unified.Local20.Window.zoom_pred
#print axioms Unified.Local20.Window.speed_pred
#print axioms Unified.Local20.Window.zoom_pred
