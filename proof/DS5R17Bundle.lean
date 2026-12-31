import DS5R17Flow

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

open SHEUnified.Group19.Killed (Right FixedPull)
open DotCM.Canon (driver law Sample history)
open DS5.WhitePush (price)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {W : WhiteNoise P F}

open DS5.WhitePush (up down score cell)
open DS5.Ordered
open DS5.Gate09 (selected)
open Unified.DotTakeover.Zoom (flag)
variable {X : Paths.Process (WhiteSpace W)} {τ : ℝ≥0} {y : ℝ} {w₁ : WhiteSpace W → ℝ}

set_option maxHeartbeats 1200000
variable {small : s J ≤ 1/8} {ha : 0 ≤ A} {v : Label (s J) → WhiteSpace W → ℝ}

/-- Products, compactness and strict spectral input do not occur in this
    per-label stochastic task. The data are supplied on the original driver. -/
def Evolve (γ : ℝ) : Prop :=
  let k := growthHeightExponent 2 γ
  ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (W : WhiteNoise P F) {μ : State} {X : Paths.Process (WhiteSpace W)}
    {x : Paths.Field (WhiteSpace W)} {reg : Fixed 2},
    WhitePath (driver W unitLaw) reg.scheme γ μ X x →
    ∀ {τ : ℝ≥0} {y : ℝ} {w₁ : WhiteSpace W → ℝ} {J : ℕ}
      {q H K A b R p₀ C : ℝ} (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8)
      (ha : 0 ≤ A), 0 < b → 0 < p₀ → 0 < R → 0 < C → k+1/2 < H →
    ∀ a₀ : Signal W X τ y w₁ k b A (s J) R p₀,
      ∃ g : Signal.Evolution a₀ hk small q, g.walsh ha H C hq

theorem assemble (small : s J ≤ 1/8) (ha : 0 ≤ A)
    (l : ∀ i : labels (s J), Signal W X i.val.1.toNNReal i.val.2
      (byLabel (s_pos J) v i) k b A (s J) R p₀)
    (supply : ∀ i, ∃ e : Signal.Evolution (l i) hk small q, e.walsh ha H C hq) :
    ∃ g : WhiteFamily W unitLaw q H (k+1/2) K A J v hq hk C, g.linked X k b p₀ R := by
  choose e he using supply
  let g : WhiteFamily W unitLaw q H (k+1/2) K A J v hq hk C :=
    { path := fun σ i => (l i).path hk small q (e i).tail σ
      stop := fun σ i => (e i).stopped ha H σ
      time := by
        intro σ i
        have t : (5:ℝ)/4 ≤ i.val.1 := i.property.1.1
        exact Real.coe_toNNReal _ (by linarith : 0 ≤ i.val.1)
      centre := fun _ _ => rfl
      weights := fun _ _ => Filter.EventuallyEq.rfl
      driver_eq := fun σ i => he i σ }
  refine ⟨g,?_⟩
  intro i
  exact ⟨rfl,(e i).selected ha H,(l i).gate,(e i).plus ha H,(e i).minus ha H,
    (e i).right,(l i).inverse_right hk small q (e i).tail (e i).right,
    (l i).fixed_pull hk small q (e i).tail⟩

end DS5.RealRows
