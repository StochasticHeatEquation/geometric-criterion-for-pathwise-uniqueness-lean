import R5Transition
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

open Localized Local16
universe v
abbrev QLaw := ℝ → FiniteMeasure ℝ → Measure (FiniteMeasure ℝ)

def ret (Q : QLaw) (b L ε : ℝ) (ν : FiniteMeasure ℝ) : ℝ :=
  (Q b ν).real {nu | L⁻¹ < heat nu 1 0 ∧ heat nu 128 0 < L-2*ε}

def Interior (Q : QLaw) (ρ : ℝ) : Prop :=
  ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ε c d : ℝ, 0 < ε ∧ 0 < c ∧ 0 < d ∧
    ∀ b : ℝ, 0 < b → b ≤ d → ∀ ν : FiniteMeasure ℝ,
      (ν : Measure ℝ) ∈ box (2*L) → c*b^ρ ≤ ret Q b L ε ν

def InitialMoment (α γ q : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {U : Paths.Process Ω} {f : Paths.Field Ω} {d : ClockRoot.Driver P F α}
        {ξ : ℝ} {hξ : 0 < ξ} {A : Set ℝ} {ho : A.OrdConnected}
        {hbnd : α < 2 → Bornology.IsBounded A} {hf : α = 2 → A = Set.univ},
    SchemePath d (.regularized ξ hξ A ho hbnd hf) γ μ U f →
    ∀ {u y : ℝ}, 1 < u → u ≤ 2 → |y| ≤ 1 →
      let X := fun z => heat (U (u-1).toNNReal z) 1 y
      Integrable (fun z => |X z-heat μ u y|^q) P ∧
        (∫ z, |X z-heat μ u y|^q ∂P) ≤ M

def GoodScale (Q : QLaw) (α γ j q k r : ℝ) : Prop :=
  ∀ b L ε : ℝ, 0 < b → b < 1 → 0 < L → 0 < ε →
    (∀ ν : FiniteMeasure ℝ, (ν : Measure ℝ) ∈ box (2*L) → 8*b^r ≤ ret Q b L ε ν) →
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {U : Paths.Process Ω} {f : Paths.Field Ω} {d : ClockRoot.Driver P F α}
        {ξ : ℝ} {hξ : 0 < ξ} {A : Set ℝ} {ho : A.OrdConnected}
        {hbnd : α < 2 → Bornology.IsBounded A} {hf : α = 2 → A = Set.univ},
      ξ ≤ ξ₀ → Set.Icc (-R) R ⊆ A →
      ∀ {μ : FiniteMeasure ℝ}, SchemePath d (.regularized ξ hξ A ho hbnd hf) γ μ U f →
        ∀ u y : ℝ, 1 ≤ u → u ≤ 2 → |y| ≤ 1 → ∀ i < N,
          let θ := b^(q*(1-j/2)/α/(2*q))
          let E := stepEvent U b k L K θ u y i
          MeasurableSet E ∧ ∀ᵐ z ∂P.restrict (atBox U b k L u y i),
            b^r ≤ (P[E.indicator (fun _ => (1:ℝ)) | F (clock b u i)]) z

theorem small_ratio {ρ r c : ℝ} (hr : ρ < r) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ b : ℝ, 0 < b → b ≤ d → 8*b^r ≤ c*b^ρ := by
  refine ⟨(c/8)^(r-ρ)⁻¹,by positivity,?_⟩
  intro b hb hd
  have h := Real.rpow_le_rpow hb.le hd (sub_pos.mpr hr).le
  rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ (sub_pos.mpr hr).ne',Real.rpow_one,
    Real.rpow_sub hb] at h
  linarith [(div_le_iff₀ (by positivity : 0 < b^ρ)).mp h]
#print axioms small_ratio
end RectangleScreen
