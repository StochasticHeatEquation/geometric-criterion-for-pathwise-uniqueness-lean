import DS5R17Motion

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
open Group06.Disjoint
variable {small : s J ≤ 1/8}

set_option maxHeartbeats 900000

/-- The only unconstructed measure here is the positive killed tail. The
    full gap is computed from X and the inverse sign has no free path. -/
abbrev Evolution (a₀ : Signal W X τ y w₁ k b A (s J) R p₀)
    (hk : 0 < K) (small : s J ≤ 1/8) (q : ℝ) :=
  Dynamics (law W unitLaw) (history W unitLaw) τ a₀.balance (a₀.path hk small q)

variable {a₀} (g : Evolution a₀ hk small q)

theorem Evolution.dominates (σ : Bool) (r : ℝ≥0) (hr : r ∈ Icc τ 2) :
    (a₀.path hk small q g.tail σ).mass r ≤ᵐ[law W unitLaw] a₀.balance σ r := by
  cases σ
  · have e := (DotCM.Canon.qmp_T W unitLaw (-DotCM.unitCell (cell τ y (s J)))).ae (g.dom r hr)
    filter_upwards [e] with z hz
    rw [inverse_mass,balance_inverse]
    exact hz
  · exact g.dom r hr

theorem Evolution.obs (σ : Bool) (r : ℝ≥0) (hr : r ∈ Icc τ 2) :
    Measurable[history W unitLaw r]
      (fun z => ((a₀.path hk small q g.tail σ).ν r z).toMeasure) := by
  cases σ
  · have m := (g.adapted r hr).comp
      (DotCM.Canon.past_T W unitLaw (-DotCM.unitCell (cell τ y (s J))) r)
    exact m
  · exact g.adapted r hr

def Evolution.stopped (ha : 0 ≤ A) (H : ℝ) (σ : Bool) :
    Stopped (law W unitLaw) (history W unitLaw)
      (a₀.path hk small q g.tail σ) H (k+1/2) A where
  w := w₁
  wm := a₀.wm
  wb := a₀.wb
  cut := a₀.mask σ
  mc := a₀.mask_meas σ
  M := a₀.balance σ
  mart := g.mart σ
  mn := by
    intro r hr
    filter_upwards [g.dominates σ r hr] with z h
    exact le_trans (show 0 ≤ (a₀.path hk small q g.tail σ).mass r z from
      measureReal_nonneg) h
  exitBound := a₀.balance_bound ha σ
  dom := g.dominates σ
  adapted := g.obs σ
  localTest := g.localTest σ

def Evolution.walsh (ha : 0 ≤ A) (H C : ℝ) (hq : 2 < q) : Prop :=
  ∀ σ c V (me : MeasurableSet ((g.stopped ha H σ).trial.success c V)),
    FarPair.OnWalsh ((g.stopped ha H σ).trial.label C hq hk (s_pos J) me) (driver W unitLaw)

theorem Evolution.selected (ha : 0 ≤ A) (H : ℝ) :
    let p := (g.stopped ha H true).trial
    ∀ᵐ z ∂(law W unitLaw).restrict p.cut, z ∈ selected p X
      (up W unitLaw τ y (s J)) (a₀.initial true)
        (.white (driver W unitLaw)) k b R :=
  a₀.start

theorem Evolution.plus (ha : 0 ≤ A) (H : ℝ) :
    let p := (g.stopped ha H true).trial
    ∀ᵐ z ∂law W unitLaw, ∀ r : ℝ≥0, r ≤ 2-p.t →
        p.M (r+p.t) z = gapAt p.cut X p.t (up W unitLaw τ y (s J)) id r z := by
  exact ae_of_all _ fun z r _ => by
    change gapAt a₀.S X τ (up W unitLaw τ y (s J)) id (r+τ-τ) z = _
    rw [add_tsub_cancel_right]
    <;> rfl

theorem Evolution.minus (ha : 0 ≤ A) (H : ℝ) :
    let p := (g.stopped ha H false).trial
    ∀ᵐ z ∂law W unitLaw, ∀ r : ℝ≥0, r ≤ 2-p.t →
        p.M (r+p.t) z = gapAt p.cut X p.t id (down W unitLaw τ y (s J)) r z := by
  exact ae_of_all _ fun z r _ => by
    change gapAt (a₀.mask false) X τ id (down W unitLaw τ y (s J)) (r+τ-τ) z = _
    rw [add_tsub_cancel_right]
    <;> rfl

end Signal
end DS5.RealRows
