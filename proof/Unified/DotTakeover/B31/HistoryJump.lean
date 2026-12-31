import Unified.DotTakeover.B31.HistoryMarked

/-! No assumed realization on the conditional sample space. The full
original PRM pulled along the first projection drives the solution.
The countable code captures all marked counts modulo null events by
Unified.Couple.jumpCode_complete. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace Unified.Stable
namespace Mark


variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {α : Index} {D : MarkedPRM α P F}
    {L : Ω → B} {ξ : B → FiniteMeasure ℝ} {γ : ℝ}
    {v : Paths.Field Ω} {X : Paths.Process Ω}

abbrev JointMarks := Space × (Couple.JumpIndex → ℝ)

def marks (D : MarkedPRM α P F) (v : Paths.Field Ω) (ω : Ω) : JointMarks :=
  (path v ω,Couple.jumpCode D ω)

abbrev fibre (D : MarkedPRM α P F) (v : Paths.Field Ω) (L : Ω → B) (b : B) :=
  P.compProd (draw D L (jumpPair D v) b)

def JumpOutput (D : MarkedPRM α P F) (γ : ℝ) (v : Paths.Field Ω)
    (L : Ω → B) (b : B) (μ : FiniteMeasure ℝ) : Prop :=
  let Q := fibre D v L b
  let u := display (Prod.fst ∘ added Q)
  ∃ (E : MarkedPRM α (extended Q) (joined Q F)) (Y : Paths.Process (Extension Q)),
    E.N = D.N ∘ outcome Q ∧
    (∀ A, E.count A = D.count A ∘ outcome Q) ∧
    Shift.JumpStart E γ (fun _ => μ) Y u ∧ Identifies (extended Q) u Y ∧
    path u = Prod.fst ∘ added Q ∧
    (extended Q).map (jumpPair E u) = condDistrib (jumpPair D v) L P b ∧
    (extended Q).map (marks E u) = condDistrib (marks D v) L P b

theorem initial_jump (hL : Measurable[F 0] L) (hξ : Measurable ξ)
    (h : Shift.JumpEvolution D γ (ξ ∘ L) X v) :
    ∀ᵐ b ∂P.map L, JumpOutput D γ v L b (ξ b) := by
  have hp := h.paths.predictable
  have hl := jump_local h
  have hz : Measurable (jumpPair D v) := stable_pair_meas D hp hl
  have ha : Admissible α.val γ :=
    ⟨α.property.1,α.property.2.le,h.admissible.1,h.admissible.2⟩
  filter_upwards [initial_jump_replay hL hξ h,causal_draw D hL hz (stable_past D hp hl),
    mix_driver D hL hz (stable_counts D),mix_driver D hL hz (code_counts D)]
      with b hr hk hs hc
  let Q := fibre D v L b
  let E := driver D hk
  let Z := Prod.fst ∘ added Q
  have he : (extended Q).map (fun z => (Z z,Limit.stable E z)) =
      condDistrib (jumpPair D v) L P b := by
    refine Eq.trans (b:=(extended Q).map (fun z => (Z z,Limit.stable D (outcome Q z)))) ?_ hs
    exact Measure.map_congr ((stable_driver D hk).mono fun z hz' =>
      congrArg (fun r => (Z z,r)) hz')
  obtain ⟨Y,hy,hu,hp',hm⟩ := jump_output (D:=E) (Z:=Z) ha hr
    (meas_added Q).fst (added_past Q F) he
  refine ⟨E,Y,rfl,fun _ => rfl,hy,hu,hp',hm,?_⟩
  unfold marks
  rw [hp']
  exact hc

end Mark
end SHEUnified.Group11.Fibre
