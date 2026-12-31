import DS5R17Money
import DS5R17Table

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

variable (a₀ : Signal W X τ y w₁ k b A (s J) R p₀)
namespace Signal
variable {small : s J ≤ 1/8}

open DS5.Success.V8 (pullMass)
open Group06.Disjoint
set_option maxHeartbeats 1100000

def trim (tail : ℝ≥0 → WhiteSpace W → State) : ℝ≥0 → WhiteSpace W → State :=
  fun r => a₀.S.indicator (tail r)

theorem empty_test (hk : 0 < K) (small : s J ≤ 1/8) (q : ℝ)
    (tail : ℝ≥0 → WhiteSpace W → State)
    (v r : ℝ≥0) {z : WhiteSpace W} (hz : z ∉ a₀.S) :
    (a₀.path hk small q (a₀.trim tail) true).test v r z = 0 := by
  let p := a₀.path hk small q (a₀.trim tail) true
  have e : (p.ν r z).toMeasure = 0 := by
    have δ : p.δ z = 0 := a₀.initial_zero true hz
    have c : p.tail r z = 0 := indicator_of_notMem hz (tail r)
    rw [Origin.ν,FiniteMeasure.restrict_measure_eq]
    split <;> simp [δ,c]
  change p.test v r z = 0
  rw [Origin.test,e,integral_zero_measure]

theorem reflected_test (hk : 0 < K) (small : s J ≤ 1/8) (q : ℝ)
    (tail : ℝ≥0 → WhiteSpace W → State) (v : ℝ≥0) :
    (a₀.path hk small q (a₀.trim tail) false).test v =
      pullMass (a₀.mask false) (down W unitLaw τ y (s J))
        ((a₀.path hk small q (a₀.trim tail) true).test v) := by
  funext r z
  rw [inverse_test,pullMass]
  by_cases e : z ∈ a₀.mask false
  · rw [indicator_of_mem e]
  · rw [indicator_of_notMem e]
    exact a₀.empty_test hk small q tail v r e

/-- These four properties concern only the actual positive killed path. -/
structure PositiveData (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (τ : ℝ≥0) (M : ℝ≥0 → Ω → ℝ) (p : Origin Ω K q J) : Prop where
  dom : ∀ r ∈ Icc τ 2, p.mass r ≤ᵐ[P] M r
  adapted : ∀ r ∈ Icc τ 2, Measurable[F r] (fun z => (p.ν r z).toMeasure)
  localTest : ∀ v ∈ Icc τ 2, LocalOn P F τ v (p.test v)
  right : Right P τ 2 p.mass

def lift {x : Paths.Field (WhiteSpace W)} {reg : Fixed 2}
    (sol : WhitePath (driver W unitLaw) reg.scheme γ μ X x)
    (hk : 0 < K) (small : s J ≤ 1/8) (q : ℝ)
    (tail : ℝ≥0 → WhiteSpace W → State)
    (pos : PositiveData (law W unitLaw) (history W unitLaw) τ (a₀.balance true)
      (a₀.path hk small q (a₀.trim tail) true)) :
    Evolution a₀ hk small q where
  tail := a₀.trim tail
  mart := a₀.full_mart sol small
  dom := pos.dom
  adapted := pos.adapted
  right := pos.right
  localTest := by
    intro σ v hv
    cases σ
    · obtain ⟨d⟩ := (a₀.changes_at small).2
      rw [reflected_test]
      exact d.loc (pos.localTest v hv)
    · exact pos.localTest v hv

end Signal

/-- Per Gaussian label, only the positive evolution and its two actual
    physical Walsh integral representations remain. -/
def WhiteLocal (γ : ℝ) : Prop :=
  let k := growthHeightExponent 2 γ
  ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (W : WhiteNoise P F) {μ : State} {X : Paths.Process (WhiteSpace W)}
    {x : Paths.Field (WhiteSpace W)} {reg : Fixed 2}
    (sol : WhitePath (driver W unitLaw) reg.scheme γ μ X x),
    ∀ {τ : ℝ≥0} {y : ℝ} {w₁ : WhiteSpace W → ℝ} {J : ℕ}
      {q H K A b R p₀ C : ℝ} (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8)
      (ha : 0 ≤ A), 0 < b → 0 < p₀ → 0 < R → 0 < C → k+1/2 < H →
    ∀ a₀ : Signal W X τ y w₁ k b A (s J) R p₀,
      ∃ (tail : ℝ≥0 → WhiteSpace W → State)
        (pos : Signal.PositiveData (law W unitLaw) (history W unitLaw) τ (a₀.balance true)
          (a₀.path hk small q (a₀.trim tail) true)),
        (a₀.lift sol hk small q tail pos).walsh ha H C hq

theorem evolve_of_local (rows : WhiteLocal γ) : Evolve γ := by
  intro Ω m P pr F fc rc W μ X x reg sol τ y w₁ J q H K A b R p₀ C hq hk sm ha hb hp hR hC hH a₀
  obtain ⟨tail,pos,drive⟩ := rows W sol hq hk sm ha hb hp hR hC hH a₀
  exact ⟨a₀.lift sol hk sm q tail pos,drive⟩

end DS5.RealRows
