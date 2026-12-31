import DS5R16Finite

/-! Conditional final application. The gain and the single-scale physical
    construction are still required, with the actual spectral parameter. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17

theorem white_detection {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (gain : UnitGain.{0} 2 γ)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y := by
  have ad : RootAux.Admissible 2 γ :=
    ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  apply white_admissible_of_supply.{u,0,u} hg hr gain
  intro μ hμ
  exact white_supply hμ ad (white_meshes ad witness hμ (rows μ hμ))

#print axioms white_detection

theorem marked_detection {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (gain : UnitGain.{0} j.val γ)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  have ad : RootAux.Admissible j.val γ :=
    ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  apply mark_admissible_of_supply.{u,0,u} hg hr gain
  intro μ hμ
  exact marked_supply hμ ad (marked_meshes ad witness hμ (rows μ hμ))

#print axioms marked_detection

end DS5.RealRows
