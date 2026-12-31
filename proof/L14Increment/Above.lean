import L14Increment.L12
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

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

universe v

theorem alpha_inj : Function.Injective orderedAlpha := by
  intro i k h
  cases i with
  | none =>
    cases k with
    | none => rfl
    | some b => exact (b.property.2.ne h.symm).elim
  | some a =>
    cases k with
    | none => exact (a.property.2.ne h).elim
    | some b => exact congrArg some (Subtype.ext h)

def AtIndex (i : Option Stable.Index) (γ : ℝ) : Prop :=
  ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 → moment δ 4 < 1 → moment δ 4 < moment ν 4 →
    ∃ w : OrderedWeakPair.{0} i γ ν δ, Group12.Increment.GapEquation w

theorem exact_index :
    Group12.Increment.GapCoupling (orderedAlpha i) γ ↔ AtIndex i γ := by
  constructor
  · exact fun h => h i rfl
  · intro h k e
    obtain rfl := alpha_inj e
    exact h

def WhiteAbove : Prop := ∀ γ : ℝ, 1 < 2 * γ → γ < 1 → AtIndex none γ

def StableAbove : Prop := ∀ a : Stable.Index, ∀ γ : ℝ, 1 < a.val * γ → γ < 1 →
  AtIndex (some a) γ

theorem above_iff :
    (∀ i : Option Stable.Index, ∀ γ : ℝ, 1 < orderedAlpha i * γ → γ < 1 →
      Group12.Increment.GapCoupling (orderedAlpha i) γ) ↔ (WhiteAbove ∧ StableAbove) := by
  constructor
  · intro h
    exact ⟨fun g l u => exact_index.mp (h none g l u),
      fun a g l u => exact_index.mp (h (some a) g l u)⟩
  · rintro ⟨white,stable⟩ j g l u
    apply exact_index.mpr
    cases j with
    | none => exact white g l u
    | some a => exact stable a g l u

theorem spectral_above (i : Option Stable.Index) (hl : 1 < orderedAlpha i * γ) (hu : γ < 1)
    (h : AtIndex i γ) :
    let hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1 :=
      ⟨(div_le_iff₀ (zero_lt_one.trans (alpha_range i).1)).mpr (by rw [mul_comm]; exact hl.le),hu⟩
    ∃ (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{v} (orderedAlpha i) γ (orderedKernel.{v} i hg) ρ H G ∧
      rigidData.{v} i hg ρ H ∧ ∀ b ∈ Ioo (0:ℝ) 1,
        ZoomBridge.Literal.PaperSmoothing (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b :=
  rigid_data_of_gap.{v} i _ (exact_index.mpr h)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.alpha_inj
#print axioms SHEUnified.L14Increment.exact_index
#print axioms SHEUnified.L14Increment.above_iff
#print axioms SHEUnified.L14Increment.spectral_above
