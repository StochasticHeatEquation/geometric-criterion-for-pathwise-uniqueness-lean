import DS5R17Signal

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
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 62000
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

variable (a₀ : Signal W X τ y w₁ k b A h R p₀)
namespace Signal

def mask (σ : Bool) : Set (WhiteSpace W) :=
  if σ then a₀.S else down W unitLaw τ y h ⁻¹' a₀.S

def initial (σ : Bool) : WhiteSpace W → State :=
  if σ then a₀.S.indicator a₀.Δ else (a₀.S.indicator a₀.Δ) ∘ down W unitLaw τ y h

theorem mask_meas (σ : Bool) : MeasurableSet[history W unitLaw τ] (a₀.mask σ) := by
  cases σ
  · exact DotCM.Canon.past_T W unitLaw (-DotCM.unitCell (cell τ y h)) τ a₀.mc
  · exact a₀.mc

theorem initial_meas (σ : Bool) :
    Measurable[history W unitLaw τ] (a₀.initial σ) := by
  cases σ
  · exact (a₀.mΔ.indicator a₀.mc).comp (DotCM.Canon.past_T W unitLaw (-DotCM.unitCell (cell τ y h)) τ)
  · exact a₀.mΔ.indicator a₀.mc

theorem initial_zero (σ : Bool) {z : WhiteSpace W} (hz : z ∉ a₀.mask σ) :
    a₀.initial σ z = 0 := by
  cases σ
  · exact indicator_of_notMem (show down W unitLaw τ y h z ∉ a₀.S from hz) a₀.Δ
  · exact indicator_of_notMem (show z ∉ a₀.S from hz) a₀.Δ

theorem initial_pull (z : WhiteSpace W) :
    a₀.initial false (up W unitLaw τ y h z) = a₀.initial true z := by
  change a₀.S.indicator a₀.Δ (down W unitLaw τ y h (up W unitLaw τ y h z)) =
    a₀.S.indicator a₀.Δ z
  have inv : down W unitLaw τ y h (WhitePush.up W unitLaw τ y h z) = z :=
    DotCM.Canon.T_inverse W unitLaw (DotCM.unitCell (cell τ y h)) z
  rw [inv]

theorem start :
    ∀ᵐ z ∂(law W unitLaw).restrict a₀.S, 0 < w₁ z ∧
      X τ (up W unitLaw τ y h z) = X τ z + a₀.initial true z ∧
      b*h^(k+1/2) ≤ total (a₀.initial true z) ∧ total (a₀.initial true z) ≤ A*h^(k+1/2) ∧
      Profile y k A h (a₀.initial true z) (X τ z) ∧ |score W unitLaw (cell τ y h) z| ≤ R := by
  filter_upwards [ae_restrict_mem ((history W unitLaw).le _ _ a₀.mc),
    a₀.event,ae_restrict_of_ae a₀.increment] with z hz he hi
  rw [show a₀.initial true z = a₀.Δ z from indicator_of_mem hz a₀.Δ]
  exact ⟨he.1,hi he.1,he.2⟩

theorem on_cut (z : WhiteSpace W) :
    up W unitLaw τ y h z ∈ a₀.mask false ↔ z ∈ a₀.S := by
  change down W unitLaw τ y h (up W unitLaw τ y h z) ∈ a₀.S ↔ _
  have inv : down W unitLaw τ y h (WhitePush.up W unitLaw τ y h z) = z :=
    DotCM.Canon.T_inverse W unitLaw (DotCM.unitCell (cell τ y h)) z
  rw [inv]

end Signal
end DS5.RealRows
