import DotBias6.Sequence
import DotBias6.WhiteMass
import DotBias6.Stable

/-! The stopping times and the entropy curve for each branch, starting
from the ordered same-input solutions. No shifted white noise is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

def LowConclusion (P : Measure Ω) (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (α G K : ℝ) : Prop :=
    let Q := Bias.law P Z T
    ∃ θ : Ω → WithTop ℝ≥0, IsStoppingTime F θ ∧ (∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) ∧
      IsProbabilityMeasure (stopLaw P Z θ) ∧
      (∀ A, MeasurableSet A → |(stopLaw P Z θ).real A - Q.real A| ≤ remainder G K) ∧
      Monotone (H Q Z θ) ∧ H Q Z θ T ≤ lowConstant α * (1+G) ∧
      (∀ s, Integrable (fun ω => stoppedProcess Z θ s ω * log (stoppedProcess Z θ s ω)) P ∧
        H Q Z θ s = ∫ ω, stoppedProcess Z θ s ω * log (stoppedProcess Z θ s ω) ∂P) ∧
      ∀ v c : ℝ, 0 ≤ v → (∀ t ∈ Icc (5/4:ℝ) (3/2), t+c+v ≤ (T:ℝ)) →
        oscAverage Q Z c v ≤ ENNReal.ofReal (lowConstant α * (1+G) * v + remainder G K / 4)

theorem white_low
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) {K G : ℝ} (hg : 0 < G)
    (hG : (∫ ω, min K (log (ratio X Y d T ω)) ∂Bias.law P (ratio X Y d) T) < G) :
    LowConclusion P F (ratio X Y d) T 2 G K := by
  obtain ⟨hm,hn,h0,hc,_⟩ := white_ratio hx hy ho hd he
  exact low_entropy hm hn hc h0 (by norm_num : (1:ℝ) < 2) hg hG
    (ae_of_all _ (white_eligible hx hy ho hd he T))

theorem white_stopped_log
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) {K G l : ℝ} (hl : 1 < l) (hlK : l < K-1)
    (hG : (∫ ω, min K (log (ratio X Y d T ω)) ∂Bias.law P (ratio X Y d) T) < G) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    ∀ θ : Ω → WithTop ℝ≥0, (∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) →
      (∀ᵐ ω ∂Q, ∀ t < (θ ω).untopA, log (Z t ω) < l) →
      EntropyThrough Q F Z θ (G + 1 / (2-1)) ∧
      (∀ ζ, IsStoppingTime F ζ → ζ ≤ θ →
        Integrable (fun ω => negLog (stoppedValue Z ζ ω)) Q ∧
        (∫ ω, negLog (stoppedValue Z ζ ω) ∂Q) ≤ 1 / exp 1) := by
  intro Z Q θ ht hpre
  obtain ⟨hm,hn,h0,hc,_⟩ := white_ratio hx hy ho hd he
  exact uniform_stopped_log_entropy hm hn hc h0 (by norm_num : (1:ℝ)<2) hl hlK hG
    (white_eligible hx hy ho hd he T l (zero_lt_one.trans hl)) hpre ht

variable {a : Stable.Index} {D : Stable.MarkedPRM a P F} {A : Set ℝ} {ξ : ℝ}

theorem stable_low
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) {K G : ℝ}
    (hG : (∫ ω, min K (log (ratio X Y d T ω)) ∂Bias.law P (ratio X Y d) T) < G) (hg : 0 < G) :
    LowConclusion P F (ratio X Y d) T a.val G K := by
  have h := stable_mass_change ha hA hξ hγ hx hy ho hd he T
  exact low_entropy h.density (ratio_nonneg ho hd) (ratio_paths hx hy d)
    (ratio_initial hx hy hd he) a.property.1 hg hG h.overshoot

#check @white_low
#check @stable_low
#print axioms white_low
#print axioms white_stopped_log
#print axioms stable_low
end DotBias6
