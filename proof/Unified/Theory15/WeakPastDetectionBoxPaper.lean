import Unified.Theory15.WeakPastDetectionBox

/-! Explicit finite-state normalization and the two original noise
branches. Centres are chosen before the sample, with a dyadic integer
d and a common box for all the returns. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ

theorem boundary_zoom_evaluation (ν : FM) {s : ℝ} (hs : 0 < s) (k x : ℝ)
    (E : Set ℝ) (hE : MeasurableSet E) :
    (zoomState ν s k x : Measure ℝ) E =
      ENNReal.ofReal (s^(-k-1/2)) * (ν : Measure ℝ) ((fun y => x + Real.sqrt s*y) '' E) := by
  have e : (fun y => (y-x)/Real.sqrt s) ⁻¹' E = (fun y => x+Real.sqrt s*y) '' E := by
    ext y
    have hp := (Real.sqrt_pos.mpr hs).ne'
    constructor
    · intro h
      exact ⟨(y-x)/Real.sqrt s,h,by field_simp; ring⟩
    rintro ⟨z,hz,rfl⟩
    change (x+Real.sqrt s*z-x)/Real.sqrt s ∈ E
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hp]
    exact hz
  change zoomLaw ν s k x E = _
  rw [zoomLaw,smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) hE,e]

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α γ T l a c r : ℝ}

theorem power_boundary_box_recurrence
    (sol : (α = 2 ∧ ∃ W : WhiteNoise P F, Gaussian.WeakSolution W γ μ X u) ∨
      ∃ δ : Stable.Index, α = δ.val ∧ ∃ N : Stable.MarkedPRM δ P F,
        Stable.LocalWeakSolution N γ μ X u)
    (ht : 0 < T) (hl : l < a) (ac : a ≤ c) (hr : c < r) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ M : ℝ, 0 < M ∧ ∃ D : Set ℝ, D.Countable ∧ D ⊆ Ioo l r ∧
      let b := (1/2:ℝ)^d
      let k := (3-α)/(2*(α-α*γ))
      ∀ᵐ w ∂P, (recoveredBoundary X T w ∩ Icc a c).Nonempty →
        ∃ᶠ j : ℕ in atTop, ∃ x ∈ D,
          let s := T*b^j
          Ioo (x - Real.sqrt s) (x + Real.sqrt s) ⊆ Ioo l r ∧
          (M⁻¹ ≤ heatMoment (zoomState (X (T-s).toNNReal w) s k x) 1 ∧
            heatMoment (zoomState (X (T-s).toNNReal w) s k x) 128 ≤ M) := by
  have given : ∃ K, BoundaryPower P F μ X u K α γ := by
    rcases sol with ⟨rfl,W,h⟩ | ⟨δ,rfl,N,h⟩
    · exact ⟨Shift.whiteKernel.{v} h.admissible,Or.inl ⟨W,h,rfl,rfl⟩⟩
    exact ⟨Shift.jumpKernel.{v} (b:=δ) h.admissible,Or.inr ⟨δ,N,h,rfl,rfl⟩⟩
  obtain ⟨K,input⟩ := given
  obtain ⟨b,_,⟨d,hd,rfl⟩,M,hm,D,cd,_,inside,frequent⟩ :=
    boundary_box_recurrence_actual input ht hl ac hr
  exact ⟨d,hd,M,hm,D,cd,inside,frequent⟩

end Unified.Theory15
end

#check @Unified.Theory15.boundary_zoom_evaluation
#print axioms Unified.Theory15.boundary_zoom_evaluation
#check @Unified.Theory15.power_boundary_box_recurrence
#print axioms Unified.Theory15.power_boundary_box_recurrence
