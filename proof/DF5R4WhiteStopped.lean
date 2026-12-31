import DF5R3WhiteWindow
import Unified.Local20.WindowUnstop
import Unified.ConvMild

/-! Gaussian space-time L² norm, first moment. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window.White
open scoped Unified.Conv
open Couple.Lip
set_option maxHeartbeats 800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {ρ : Ω → WithTop ℝ≥0} {M L : ℝ≥0 → Ω → Conv.Space}

theorem white_keep_fin (px : Shift.WhiteEvolution W γ ξ X u) (T : ℝ≥0) (ρ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock 2 0 T (keep T γ ρ u) ω ≠ ∞ := by
  filter_upwards [px.conv_clock T] with ω hw
  refine ne_top_of_le_ne_top hw (Tail.clock_mono (by norm_num : (0:ℝ) ≤ 2) ?_ _ _ _)
  intro s w y
  unfold keep
  split <;> simp


theorem white_keep_before (px : Shift.WhiteEvolution W γ ξ X u) (hr : IsStoppingTime F ρ)
    (j : Tail.Walsh W Conv.basis (Conv.integrand_pred px.paths.predictable T γ) (px.conv_clock T) M)
    (k : Tail.Walsh W Conv.basis (keep_pred hr px.paths.predictable T γ) (white_keep_fin px T ρ) L) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ ρ ω →
      (M T ω) p = (L T ω) p := by
  have hz : ∀ᵐ ω ∂P, Tail.clock 2 0 T (0 : ℝ≥0 → Ω → ℝ → Conv.Space) ω ≠ ∞ := by
    filter_upwards with ω
    simp [Tail.clock,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)]
  have pz : Tail.Pred F (0 : ℝ≥0 → Ω → ℝ → Conv.Space) := measurable_const
  obtain ⟨N,hn⟩ := Tail.walsh_exists Conv.basis W pz hz
  have zero := before_support (T:=T) (τ:=ρ) (M:=M) (N:=M) (L:=N)
    (P:=P) (fun t _ b hb => Couple.white_before (t:=t) hr j j hn b
      (by intro s ω y; split <;> simp)
      (fun s ω y hs => by simp [Conv.integrand,real_inner_smul_right,hb s y hs]))
  have h := before_support (T:=T) (τ:=ρ) (M:=M) (N:=N) (L:=L)
    (P:=P) (fun t _ b hb => Couple.white_before (t:=t) hr j hn k b
      (by intro s ω y; unfold keep; split <;> simp)
      (fun s ω y hs => by simp [Conv.integrand,real_inner_smul_right,hb s y hs]))
  filter_upwards [h,zero] with ω hw h0
  filter_upwards [hw,h0] with p hp hz' hh
  have he := hz' hh
  rw [sub_self] at he
  simpa only [← he,sub_zero] using hp hh

theorem white_cut_output (px : Shift.WhiteEvolution W γ ξ X u) (hr : IsStoppingTime F ρ)
    (j : Tail.Walsh W Conv.basis (Conv.integrand_pred px.paths.predictable T γ) (px.conv_clock T) M)
    (hu : ∀ᵐ ω ∂P, Conv.Represents T (ξ ω) u M ω)
    (k : Tail.Walsh W Conv.basis (keep_pred hr px.paths.predictable T γ) (white_keep_fin px T ρ) L) :
    ∀ᵐ ω ∂P, sectionNorm ρ u T ω ≤ ‖Conv.init T (ξ ω)‖ₑ + Tail.maximum 0 T L ω := by
  have hs : Clock.spaceTime T ≤ volume := by rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self
  have hp : Tail.Pred F (stopField ρ (realField u)) := (val_pred px.paths.predictable).stopField hr
  filter_upwards [white_keep_before px hr j k,hu,k.zero] with ω hw ht hz
  calc
    sectionNorm ρ u T ω ≤ eLpNorm (Conv.init T (ξ ω) + L T ω : Conv.Space) 2 (Clock.spaceTime T) := by
      apply eLpNorm_mono_ae (slice_meas hp ω).aestronglyMeasurable
      have hm : ∀ᵐ p ∂Clock.spaceTime T, p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) T := by
        rw [Conv.spaceTime_eq]
        exact ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)
      filter_upwards [hm,hw,ae_mono hs ht.2.1,
        ae_mono hs (Lp.coeFn_add (Conv.init T (ξ ω)) (M T ω)),
        ae_mono hs (Lp.coeFn_add (Conv.init T (ξ ω)) (L T ω))] with p hz' he h1 h2 h3
      simp only [slice,stopField]
      split
      · next h =>
        rw [Conv.field,indicator_of_mem hz',h2,Pi.add_apply,he h.2] at h1
        rw [h3,Pi.add_apply,realField,h1]
      · rw [norm_zero]; exact norm_nonneg _
    _ ≤ ‖Conv.init T (ξ ω) + L T ω‖ₑ := by rw [Lp.eNorm_def]; exact eLpNorm_mono_measure _ hs
    _ ≤ ‖Conv.init T (ξ ω)‖ₑ + ‖L T ω‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by
      gcongr
      refine le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from
        ⟨T.val_nonneg,le_rfl⟩) ?_
      rw [Real.toNNReal_coe,hz 0 le_rfl,sub_zero]

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.white_keep_fin
#print axioms Unified.Local20.Window.White.white_keep_fin
#check @Unified.Local20.Window.White.white_keep_before
#print axioms Unified.Local20.Window.White.white_keep_before
#check @Unified.Local20.Window.White.white_cut_output
#print axioms Unified.Local20.Window.White.white_cut_output
