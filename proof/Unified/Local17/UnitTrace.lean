import Unified.Local17.TraceRegular

/-! On the original space take the very integrals of white_drop and jump_drop.
Use deterministic restrictions only after selecting a single continuous
or càdlàg version on the entire interval. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Bands
open Poles Physical

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ b : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem white_trace (sol : Gaussian.Solution W γ μ X u) (hb : b ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    heatTrace P F μ X 1 k 0 (1-b).toNNReal := by
  let T := (1-b).toNNReal
  have e : (T:ℝ)+b = 1 := by
    rw [show (T:ℝ) = 1-b from Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_add_cancel]
  have ht : (T:ℝ) < 1 := by linarith [hb.1]
  obtain ⟨p,l,hm,_⟩ := white_drop sol hb
  let H := fun t ω => HeatStart.evolve μ 1 0 + Real.sqrt 2 * localIntegral W p l t ω
  refine ⟨H,fun t => (hm.stronglyAdapted t).measurable.const_add _,?_,?_⟩
  · apply ae_of_all
    intro w
    have cc : Continuous (fun t => H t w) := continuous_const.add
      (continuous_const.mul ((localIntegral_spec W p l).1.1 w))
    exact ⟨fun _ => cc.continuousWithinAt,fun _ _ _ h =>
      cc.continuousWithinAt.eventually (gt_mem_nhds h),
      by simp [H,(localIntegral_spec W p l).2.1]⟩
  · intro t h1
    obtain ⟨q,j,eq⟩ := sol.smoothed t ((NNReal.coe_le_coe.mpr h1).trans_lt ht) 0
    have restr := pole_restrict (S:=T) (ε:=b) h1 0 γ u
    unfold poleField at restr
    rw [e] at restr
    have stop := Shift.stopped_local W p l (τ := fun _ => t) (isStoppingTime_const _ _) q j restr
    filter_upwards [eq,stop] with ω hω hs
    rw [hω,hs t,min_self,Real.one_rpow,one_mul]

theorem jump_trace (sol : Stable.LocalSolution D γ μ X u) (hb : b ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    heatTrace P F μ X 1 k 0 (1-b).toNNReal := by
  let T := (1-b).toNNReal
  have e : (T:ℝ)+b = 1 := by
    rw [show (T:ℝ) = 1-b from Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_add_cancel]
  have ht : (T:ℝ) < 1 := by linarith [hb.1]
  obtain ⟨I,hi,hm,_⟩ := jump_drop sol hb
  have h' : Stable.Compensated D (Stable.timeMarkField γ u
      (Mild.onTime T (MildKernel.φ ((T:ℝ)+b) 0))) I := by rw [e]; exact hi
  let z := HeatStart.evolve μ 1 0
  refine ⟨fun t w => z + I t w,fun t => (hm.stronglyAdapted t).measurable.const_add z,?_,?_⟩
  · obtain ⟨J,hj,_,_,cad⟩ := (D.exists_compensated_iff hi.predictable).mpr hi.localCost
    have nd := compensatedNoDown hi (by
      intro y
      unfold Stable.timeMarkField Mild.onTime MildKernel.φ
      exact mul_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => heatKernel_nonneg _ _) _)
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) (le_max_right _ _)) T
    filter_upwards [nd,hi.unique hj,jump_pole_zero h'] with w hw ew h0
    refine ⟨?_,?_,by simp [h0,z]⟩
    · simp_rw [ew]
      exact fun t => continuousWithinAt_const.add ((cad w).isRightContinuous t)
    · intro t ts c hc
      exact (hw t ts _ (lt_sub_iff_add_lt'.mpr hc)).mono fun s hs => lt_sub_iff_add_lt'.mp hs
  · intro t h1
    have ht' : (t:ℝ) < (T:ℝ)+b := by rw [e]; exact (NNReal.coe_le_coe.mpr h1).trans_lt ht
    obtain ⟨J,hj,eq⟩ := sol.smoothed t ht' 0
    have eq' := jump_restrict h1 h' hj
    rw [e] at eq
    filter_upwards [eq,eq'] with ω hω hs
    rw [hω,hs,Real.one_rpow,one_mul]

end Unified.Local17.Bands

#check Unified.Local17.Bands.white_trace
#print axioms Unified.Local17.Bands.white_trace
#check Unified.Local17.Bands.jump_trace
#print axioms Unified.Local17.Bands.jump_trace
