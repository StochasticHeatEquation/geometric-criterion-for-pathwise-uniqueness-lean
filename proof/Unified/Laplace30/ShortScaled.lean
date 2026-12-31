import Unified.Laplace30.ShortLaplaceProof
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}



theorem short_laplace_box (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ L B ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f : ℝ → ℝ, Test f L → (∀ x : ℝ, B < |x| → f x = 0) →
      ∀ μ ν : State, 0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
        (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_box_kernel ha hg (vanishing_actual ⟨ha.1, ha.2, hg.1, hg.2⟩)

/-- The precise parabolic specialization of the uniform path estimate.
Both the center of the transformed active interval and the translation
in the test can vary with the regularization. -/
theorem short_laplace_parabolic (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ f L, Test f L → UniformDecay {f} →
      ∀ s R₁ R₂ : ℝ, 0 < s → 0 ≤ R₁ →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ B : Strong.Fixed α, B.ξ ≤ ξ₀ → Icc (-R) R ⊆ B.A →
      ∀ y : ℝ, |y| ≤ R₁ → ∀ G : Strong.Fixed α, G.ξ = B.ξ / s^powerIndex α γ →
      (∀ x, y+Real.sqrt s*x ∈ B.A → x ∈ G.A) →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ z : ℝ, |z| ≤ R₂ → ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (v w : Paths.Field Ω),
      SchemePath D G.scheme γ (μ+ν) X v → SchemePath D G.scheme γ μ Y w →
      let g := fun x => s^(massPower α γ) * f (z+Real.sqrt s*x)
      let lo := ∫ ω, payoff g (Y T ω) ∂Q
      let hi := ∫ ω, payoff g (X T ω) ∂Q
      0 ≤ lo-hi ∧ lo-hi ≤ lo * (C * (T:ℝ)^(-massPower α γ) * mass ν + ε) := by
  obtain ⟨C,hC,h⟩ := short_laplace_origins.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht f L hf hd s R₁ R₂ hs hR ε he
  have hq := Real.sqrt_pos.mpr hs
  have hp : 0 < s^powerIndex α γ := Real.rpow_pos_of_pos hs _
  obtain ⟨ξ₀,R,hξ,hR',H⟩ := h T ht f L hf hd (s^powerIndex α γ)⁻¹
    (Real.sqrt s) (s^(massPower α γ)) (Real.sqrt s) R₁ (R₂/Real.sqrt s)
    (inv_pos.mpr hp) hq (Real.rpow_pos_of_pos hs _) hq hR ε he
  refine ⟨ξ₀,R,hξ,hR',?_⟩
  intro B hb hb' y hy G heq ha' Λ m Q ip F iF jF D z hz
  have hξ' : G.ξ = (s^powerIndex α γ)⁻¹ * B.ξ := by rw [heq,div_eq_mul_inv,mul_comm]
  have hz' : |-(z/Real.sqrt s)| ≤ R₂ / Real.sqrt s := by
    rw [abs_neg,abs_div,abs_of_pos hq]
    exact div_le_div_of_nonneg_right hz hq.le
  have a := H B hb hb' y hy G hξ' (fun x hx => ha' x (by rwa [add_comm])) Λ Q F D _ hz'
  have e : (fun x => s^(massPower α γ)*f (Real.sqrt s*(x - -(z/Real.sqrt s)))) =
      fun x => s^(massPower α γ)*f (z+Real.sqrt s*x) := by
    funext x
    rw [sub_neg_eq_add,mul_add,mul_div_cancel₀ _ hq.ne',add_comm]
  rw [e,power_eq] at a
  exact a

end Unified.Laplace30.ShortTransfer
