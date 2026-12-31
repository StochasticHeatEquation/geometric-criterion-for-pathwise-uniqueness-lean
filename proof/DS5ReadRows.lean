import DS5PreSuccess

/-! The original two physical paths discharge the cut budget in Before. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
open DS5.Cut (InitialMean DeterministicGrowth white_use marked_use)
variable {r₀ : ℝ} {j : Stable.Index} {W : GaussianAt z} {D₀ : PoissonAt j z}


open DS5.Cut (StartReading pre_success budget_of_stable budget_of_walsh)

theorem before_white_of_read [F.IsComplete P] [F.IsRightContinuous]
    {J : ℕ} {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ξ → ℝ} {x : Paths.Field Ω} {V : WhiteNoise P F}
    {reg : Fixed 2} (ad : RootAux.Admissible 2 γ)
    (orig : WhitePath V reg.scheme γ μ X x)
    (hj : h = s J)
    (edit : EditsAt p n X (futureWhite V) θ η δ b)
    (prof : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w))
    (hB : IsBrownianReal B Q) (read : StartReading p δ B Q J)
    (start : ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w)
    (drive : ∀ me : MeasurableSet (p.success (R⁻¹/2) R),
      FarPair.OnWalsh (p.label D hq hk (hj.symm ▸ s_pos J) me) V) :
    Before.{u,w} p n X θ (futureWhite V) k b p₀ J := by
  obtain ⟨ρ,pr,L,mL,f,rep,law⟩ := white_family.{u} reg ad
  have ord := (law orig p.t).orderedRestart rep edit.edit.forward
    (unedited P (futureWhite V p.t) p.mc) edit.exit.order
  have me := pre_success edit.exit ord edit.plusRight hj R
  exact before_of_budget edit prof hB (budget_of_walsh (drive me)) read start

theorem before_marked_of_read [F.IsComplete P] [F.IsRightContinuous]
    {J : ℕ} {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ξ → ℝ} {x : Paths.Field Ω} {V : MarkedPRM j P F}
    {reg : Fixed j.val} (ad : RootAux.Admissible j.val γ)
    (orig : MarkedPath V reg.scheme γ μ X x)
    (hj : h = s J)
    (edit : EditsAt p n X (futureArray V) θ η δ b)
    (prof : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w))
    (hB : IsBrownianReal B Q) (read : StartReading p δ B Q J)
    (start : ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w)
    (drive : ∀ me : MeasurableSet (p.success (R⁻¹/2) R),
      FarPair.OnStable (p.label D hq hk (hj.symm ▸ s_pos J) me) V) :
    Before.{u,w} p n X θ (futureArray V) k b p₀ J := by
  obtain ⟨ρ,pr,L,mL,f,rep,law⟩ := marked_family.{u} j reg ad
  have ord := (law orig p.t).orderedRestart rep edit.edit.forward
    (unedited P (futureArray V p.t) p.mc) edit.exit.order
  have me := pre_success edit.exit ord edit.plusRight hj R
  exact before_of_budget edit prof hB (budget_of_stable (drive me)) read start

#print axioms before_white_of_read
#print axioms before_marked_of_read
end DS5.Grid
