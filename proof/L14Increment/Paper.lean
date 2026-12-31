import L14Increment.Criterion
import Group12Main.WeakSpectral

/-! The remaining construction is stated at the exact original starts.
No claim that this input has already been supplied. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}


open Local17.Physical
universe v

def JointLimits (α γ : ℝ) (hg : 1/α ≤ γ ∧ γ < 1) :=
  ∀ i : Option Stable.Index, ∀ e : orderedAlpha i = α,
    ∀ ν δ : FiniteMeasure ℝ, ν ≠ 0 → δ ≠ 0 → moment δ 4 < 1 → moment δ 4 < moment ν 4 →
      LimitInput i (by rw [e]; exact hg) ν δ

theorem spectral_of_limits (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (limits : JointLimits α γ hg) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b :=
  Group12.spectral_and_smoothing_from_gap.{v} ha hg (coupling_of_limits hg limits)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.spectral_of_limits
