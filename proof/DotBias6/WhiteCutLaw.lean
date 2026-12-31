import DotBias6.WhiteStopMove
import DotBias6.WhiteThree
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X Y Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


open Unified.Local16
variable {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

variable [IsProbabilityMeasure P] [F.IsComplete P]

def negativeHalf (L B : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :=
  exp (-(L r ω) / 2 - B r ω / 4)

def CutLaws (F : Filtration ℝ≥0 m) (Q : Measure Ω)
    (L B : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) : Prop :=
  Martingale (stoppedProcess L σ) F Q ∧
  Martingale (stoppedProcess (fun t ω => (L t ω)^2 - 2 * B t ω) σ) F Q ∧
  Martingale (stoppedProcess (negativeHalf L B) σ) F Q

theorem cut_test_results {L B q : ℝ≥0 → Ω → ℝ}
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω)
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hc : ∀ᵐ ω ∂P, Continuous (fun r => Z r ω))
    (hs : IsStoppingTime F σ) (ht : ∀ ω, σ ω ≤ ↑T)
    (hp : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 0 < Z r ω)
    (h : Bounded (stoppedProcess X σ) (stoppedProcess q σ) F P C)
    (he : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA,
        log (Z r ω) = X r ω - q r ω/2 ∧
        L r ω = X r ω - q r ω ∧ 2 * B r ω = q r ω) :
    CutLaws F (Bias.law P Z T) L B σ := by
  obtain ⟨h₁,h₂,h₃⟩ := three_tests h
  have hu : ∀ᵐ ω ∂P, ∀ r, let t := timeCap (σ ω) r
      Z t ω = exp (X t ω - q t ω/2) ∧ L t ω = X t ω - q t ω ∧ 2 * B t ω = q t ω := by
    filter_upwards [hp,he] with ω hw g r
    let t := timeCap (σ ω) r
    have hle : t ≤ (σ ω).untopA :=
      WithTop.untopA_mono ((ht ω).trans_lt (WithTop.coe_lt_top T)).ne (min_le_right ..)
    exact ⟨(Real.exp_log (hw t hle)).symm.trans (congrArg exp (g t hle).1),(g t hle).2⟩
  refine ⟨weighted_stop_transfer hm hn h0 hc hs ht hp h₁ ?_,
    weighted_stop_transfer hm hn h0 hc hs ht hp h₂ ?_,
    weighted_stop_transfer hm hn h0 hc hs ht hp h₃ ?_⟩
  · filter_upwards [hu] with ω H t
    exact congrArg₂ (· * ·) (H t).1.symm (H t).2.1.symm
  · filter_upwards [hu] with ω H t
    exact congrArg₂ (· * ·) (H t).1.symm (congrArg₂ (· - ·)
      (congrArg (· ^ 2) (H t).2.1.symm) (H t).2.2.symm)
  · filter_upwards [hu] with ω H t
    let r := timeCap (σ ω) t
    change mode (1/2) (q r ω) (X r ω) = Z r ω * exp (-(L r ω) / 2 - B r ω / 4)
    obtain ⟨hz,hl,hb⟩ := H t
    unfold mode
    rw [hz,hl,← Real.exp_add]
    congr 1
    linarith

#print axioms cut_test_results
end DotBias6
