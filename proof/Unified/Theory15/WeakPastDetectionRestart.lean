import Unified.Theory15.WeakPastDetectionGiven
import Unified.Theory15.WeakPastDetectionPositive

/-! Exact positivity of the probability of a charge in an arbitrary
deterministic open set, conditional on the true restart state. The
nonzero-state criterion requires a strictly positive remaining time. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T : ℝ} {B : Ω → Measure ℝ}

theorem weak_open_boundary_positive (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (ne : μ ≠ 0) (U : Set ℝ) (hu : IsOpen U) (nu : U.Nonempty) :
    0 < K T.toNNReal μ (openBoundaryTest U) := by
  obtain ⟨actual,path,_,_,tr,left⟩ := weak_dyadic_data sol ht
  have law : hitLaw P F (unitHit K) X (SHEClosed.Joint.scaling α γ) ht
      (recoveredBoundary X T) :=
    hitFromState path.adapted ht left tr (Local17.Physical.actual_scaling actual)
      (fun w => (Shift.recoveredProfile (X T.toNNReal w)).continuous) (weak_fixed_density sol ht)
  have laws : ∀ t, P.map (X t) = K t μ := by
    rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
    · exact Shift.white_from_state (Local17.Zoom.start_of_weak h)
    · exact Shift.jump_from_state (Local17.Zoom.Jump.start_of_local h)
  rw [← laws T.toNNReal, Measure.map_apply path.adapted.measurable (openBoundaryTest_meas hu)]
  obtain ⟨s,x,hs,le,sub⟩ := open_contains_terminal_window ht hu nu
  let E := ballHit (recoveredBoundary X T) x (Real.sqrt s)
  have subset : E ⊆ X T.toNNReal ⁻¹' openBoundaryTest U := by
    rintro w ⟨y,hy,hx⟩
    exact ⟨y,hy,sub hx⟩
  suffices h : 0 < P E from h.trans_le (measure_mono subset)
  by_contra notpos
  have null : P E = 0 := le_antisymm (not_lt.mp notpos) bot_le
  have outside : ∀ᵐ w ∂P, w ∉ E := by
    rw [ae_iff]
    simpa using null
  have z : E.indicator (fun _ => (1:ℝ)) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [outside] with w hw
    exact indicator_of_notMem hw _
  have cz := condExp_congr_ae (m := F (T-s).toNNReal) z
  rw [condExp_zero] at cz
  apply weak_state_not_ae_zero sol ne (T-s) (sub_nonneg.mpr le)
  filter_upwards [(law.2 s x hs le).symm.trans cz] with w hw
  by_contra bad
  have nonzero := focusNonzero hs (SHEClosed.Joint.scaling α γ) x bad
  exact (positive_hit_nonzero_state actual nonzero).ne' hw

theorem zero_not_openBoundaryTest (U : Set ℝ) : (0 : FM) ∉ openBoundaryTest U := by
  have hz : ((0 : FM) : Measure ℝ) = Paths.densityMeasure (fun _ => 0) := by
    simp [Paths.densityMeasure]
  have eq := Shift.recover_spec (μ := (0 : FM)) ⟨_,continuous_const,hz⟩
  have e : (Shift.recoveredProfile (0 : FM) : ℝ → ℝ≥0) = fun _ => 0 :=
    Paths.density_unique (Shift.recoveredProfile _).continuous continuous_const (eq.symm.trans hz)
  simp [openBoundaryTest,e]

theorem actual_open_boundary_probability_iff
    (actual : Local17.Physical.actualLaw.{v} K α γ)
    (ht : 0 < T) (μ : FM) (U : Set ℝ) (hu : IsOpen U) :
    0 < K T.toNNReal μ (openBoundaryTest U) ↔ μ ≠ 0 ∧ U.Nonempty := by
  constructor
  · intro h
    constructor
    · rintro rfl
      rw [(Local17.Physical.actual_states actual).2.2,Measure.dirac_apply' _ (openBoundaryTest_meas hu),
        indicator_of_notMem (zero_not_openBoundaryTest U)] at h
      exact lt_irrefl _ h
    · by_contra ne
      rw [Set.not_nonempty_iff_eq_empty.mp ne] at h
      have e : openBoundaryTest ∅ = ∅ := by ext; simp [openBoundaryTest]
      simp [e] at h
  · rintro ⟨ne,nu⟩
    rcases actual with ⟨hg,rfl,rfl,ex⟩ | ⟨a,hg,rfl,rfl,ex⟩
    · obtain ⟨Ω,m,P,pr,F,rc,ic,W,X,u,h⟩ := ex μ ne
      exact weak_open_boundary_positive (P := P) (F := F) (X := X) (u := u)
        (α := 2) (γ := γ) (Or.inl ⟨W,h.weakSolution,rfl,rfl⟩) ht ne U hu nu
    · obtain ⟨Ω,m,P,pr,F,rc,ic,N,X,u,h⟩ := ex μ ne
      exact weak_open_boundary_positive (P := P) (F := F) (X := X) (u := u)
        (α := a.val) (γ := γ) (Or.inr ⟨a,N,h.weakSolution,rfl,rfl⟩) ht ne U hu nu

theorem given_open_conditional_pos_iff (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w)
    (U : Set ℝ) (hu : IsOpen U) (s : ℝ) (hs : 0 < s) (le : s ≤ T) :
    ∀ᵐ w ∂P,
      0 < P[({w | 0 < B w U} : Set Ω).indicator (fun _ => (1:ℝ)) | F (T-s).toNNReal] w ↔
        X (T-s).toNNReal w ≠ 0 ∧ U.Nonempty := by
  have actual := (weak_dyadic_data sol ht).1
  let _ : ∀ t, IsMarkovKernel (K t) := Local17.Physical.atStart.markov
    (Local17.Physical.actual_states actual).1
  filter_upwards [given_open_conditional sol ht supp U hu s hs.le le] with w hw
  rw [hw, Measure.real, ENNReal.toReal_pos_iff]
  have e := actual_open_boundary_probability_iff actual hs (X (T-s).toNNReal w) U hu
  exact ⟨fun h => e.mp h.1, fun h => ⟨e.mpr h,measure_lt_top _ _⟩⟩

end Unified.Theory15
end

#check @Unified.Theory15.weak_open_boundary_positive
#print axioms Unified.Theory15.weak_open_boundary_positive
#check @Unified.Theory15.zero_not_openBoundaryTest
#print axioms Unified.Theory15.zero_not_openBoundaryTest
#check @Unified.Theory15.actual_open_boundary_probability_iff
#print axioms Unified.Theory15.actual_open_boundary_probability_iff
#check @Unified.Theory15.given_open_conditional_pos_iff
#print axioms Unified.Theory15.given_open_conditional_pos_iff
