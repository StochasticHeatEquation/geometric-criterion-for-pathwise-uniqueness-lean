import Unified.Local20.WindowUnstop

/-! Comparison on the actual stopped geometric window. The density enters
only on the open-left spacetime slab. No endpoint density is selected. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ}

theorem zoom_mean (px : Stable.LocalSolution D γ μ X u) (hτ : Stopped F τ)
    (hh : 0 < h) (k x : ℝ) : FiniteWeighted P 2 (zoom u h k τ x) := by
  have h0 := zoom_finite (τ := fun _ => 0) (isStoppingTime_const (Shift.filtration hτ) 0) hh
    k x (Shift.field hτ px.paths.predictable) (T := h)
    (ae_of_all _ (by simp)) (restart_mean px hτ h)
  have he (ω : Ω) : eLpNorm' (weight • zoom (Shift.density τ u) h k (fun _ => 0) x ω) 2 slab =
      eLpNorm' (weight • zoom u h k τ x ω) 2 slab := by
    apply eLpNorm'_congr_ae
    filter_upwards [slab_time_ae] with p hp
    change weight p * zoom (Shift.density τ u) h k (fun _ => 0) x ω p =
      weight p * zoom u h k τ x ω p
    simp only [zoom,height,val,coord,Prod.map,Shift.density,NNReal.coe_zero,zero_add,
      Real.toNNReal_add (τ ω).coe_nonneg (mul_nonneg h.coe_nonneg hp.1),Real.toNNReal_coe]
  refine ⟨ae_of_all _ (zoom_meas px.paths.predictable h k τ x),?_,h0.integrable.congr ?_⟩
  · filter_upwards [h0.finite] with ω hw
    exact (he ω).symm.trans_ne hw
  · filter_upwards with ω using congrArg ENNReal.toReal (he ω)

theorem comparison (px : Stable.LocalSolution D γ μ X u) (py : Stable.LocalSolution D γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ) (hG : G ≤ hτ.measurableSpace)
    (bal : k*(a.val-a.val*γ) = (3-a.val)/2)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a)) :
    result G hτ.measurableSpace P X Y u v a γ B k x h τ := by
  obtain ⟨s,hs,⟨e⟩⟩ := Tail.basis_exists Hilbert
  let : Countable s := hs.to_subtype
  have hu := finite_sub_pred (zoom_pred hτ hh px.paths.predictable k x)
    (zoom_pred hτ hh py.paths.predictable k x) (zoom_mean px hτ hh k x) (zoom_mean py hτ hh k x)
  exact stopped_witness px py hτ hh hG hB hsmall (mass_stop px hτ).1 (mass_stop py hτ).1 hu
    (actual_equation e px py hτ hh x bal)

theorem finite_comparison (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v) (hτ : Stopped F τ) (hf : (range τ).Finite)
    (hh : 0 < h) (x : ℝ) (hG : G ≤ hτ.measurableSpace)
    (bal : k*(a.val-a.val*γ) = (3-a.val)/2)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a)) :
    result G hτ.measurableSpace P X Y u v a γ B k x h τ := by
  obtain ⟨s,hs,⟨e⟩⟩ := Tail.basis_exists Hilbert
  let : Countable s := hs.to_subtype
  refine finite_witness (e := e) px py hτ hf hh hG hB hsmall ?_ ?_ ?_ ?_
  · exact fun t _ => (mass_stop px (τ := fun _ => t) (isStoppingTime_const F t)).1
  · exact fun t _ => (mass_stop py (τ := fun _ => t) (isStoppingTime_const F t)).1
  · intro t _
    have hs' : Stopped F (fun _ => t) := isStoppingTime_const F t
    exact finite_sub_pred (zoom_pred hs' hh px.paths.predictable k x)
      (zoom_pred hs' hh py.paths.predictable k x)
      (zoom_mean px hs' hh k x) (zoom_mean py hs' hh k x)
  · exact fun t _ => actual_equation e px py (τ := fun _ => t) (isStoppingTime_const F t) hh x bal

theorem deterministic_comparison (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v) (s : ℝ≥0) (hh : 0 < h) (x : ℝ)
    (bal : k*(a.val-a.val*γ) = (3-a.val)/2)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a)) :
    result (F ((s:ℝ)-400*(h:ℝ)).toNNReal) (F s) P X Y u v a γ B k x h (fun _ => s) := by
  have hs : ((s:ℝ)-400*(h:ℝ)).toNNReal ≤ s :=
    Real.toNNReal_le_iff_le_coe.mpr (sub_le_self _ (by positivity))
  have hG : F ((s:ℝ)-400*(h:ℝ)).toNNReal ≤ (isStoppingTime_const F s).measurableSpace := by
    rw [IsStoppingTime.measurableSpace_const]
    exact F.mono hs
  have hr := comparison px py (τ := fun _ => s) (isStoppingTime_const F s) hh x hG bal hB hsmall
  rwa [IsStoppingTime.measurableSpace_const] at hr

end Unified.Local20.Window
#check Unified.Local20.Window.comparison
#print axioms Unified.Local20.Window.comparison
#print axioms Unified.Local20.Window.finite_comparison
