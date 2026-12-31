import Unified.Local20.WindowMean

/-! Remove the energy stops using the original pathwise spacetime L²
property and the uniform first moment. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
open Couple.Lip
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {ρ : Ω → WithTop ℝ≥0} {M L : ℝ≥0 → Ω → Conv.Space}

theorem evolution_mean (px : Shift.JumpEvolution D γ ξ X u) (T : ℝ≥0)
    (hmass : (∫⁻ ω, massInt u T ω ∂P) < ∞)
    (hi : Integrable (fun ω => (ξ ω : Measure ℝ).real univ) P) :
    SpaceMean P u T := by
  have hu := px.paths.predictable
  obtain ⟨B,hB,hb⟩ := uniform_budget px T hmass hi
  refine lt_of_le_of_lt (bound_fatou (V := fun n => sectionNorm (cutTime u n) u T)
    (fun n => (cut_meas (cut_stop hu n) hu T).aemeasurable) hb ?_) (lt_top_iff_ne_top.mpr hB)
  obtain ⟨M,_,hx⟩ := px.mild T
  filter_upwards [hx] with ω hw
  have hm : MemLp (slice (realField u) ω) 2 (Clock.spaceTime T) := by
    rw [Conv.spaceTime_eq]
    refine (hw.1.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    rw [Conv.field,indicator_of_mem hp]
    rfl
  have hp : PredictableField F (realField u) := val_pred hu
  have he := hm.eLpNorm_lt_top
  rw [norm_energy hp] at he
  have ht : pathEnergy (realField u) T ω ≠ ∞ := by
    intro hh
    rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact lt_irrefl _ he
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with l hl
  have hs : (T : WithTop ℝ≥0) ≤ cutTime u l ω := by
    rw [cutTime,← not_lt, energyStop_lt_iff]
    rintro ⟨s,hst,h⟩
    exact (hn.trans_le (Nat.cast_le.mpr hl)).not_ge (h.le.trans (pathEnergy_mono _ _ hst.le))
  have eq : slice (stopField (cutTime u l) (realField u)) ω =ᵐ[Clock.spaceTime T]
      slice (realField u) ω := by
    rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p h
    have h1 := Real.toNNReal_pos.mpr h.1
    have h2 := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr h.2)).trans hs
    simp only [slice,stopField,ite_eq_left (And.intro h1 h2)]
  rw [sectionNorm,eLpNorm_congr_ae eq,eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    hm.aestronglyMeasurable,ENNReal.toReal_ofNat]
  rfl

theorem restart_mean (px : Stable.LocalSolution D γ μ X u) (hτ : Stopped F τ) (T : ℝ≥0) :
    SpaceMean P (Shift.density τ u) T :=
  evolution_mean ((Shift.jump_of_solution px).restart hτ) T
    (massInt_restart px hτ T) (mass_stop px hτ).1

theorem space_mean (px : Stable.LocalSolution D γ μ X u) (T : ℝ≥0) : SpaceMean P u T := by
  have he : Shift.density (fun _ : Ω => 0) u = u := by funext t ω y; simp [Shift.density]
  simpa only [he] using restart_mean px (τ := fun _ => 0) (isStoppingTime_const F 0) T

end Unified.Local20.Window
#check Unified.Local20.Window.space_mean
#print axioms Unified.Local20.Window.space_mean
