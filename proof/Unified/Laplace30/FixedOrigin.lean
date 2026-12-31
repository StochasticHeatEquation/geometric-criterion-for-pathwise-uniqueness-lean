import Unified.Laplace30.OrdinaryShort

/-! Fixed changes of units and both moving origins. The thresholds
are chosen on the original regularization, simultaneously for all
transformed ordinary drivers and solutions. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30
universe u
set_option maxHeartbeats 1600000

theorem short_actual_origins {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ f L, Test f L → UniformDecay {f} →
      ∀ a c A d R₁ R₂ : ℝ, 0 < a → 0 < c → 0 < A → 0 < d → 0 ≤ R₁ →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ B : Strong.Fixed α, B.ξ ≤ ξ₀ → Icc (-R) R ⊆ B.A →
      ∀ y : ℝ, |y| ≤ R₁ → ∀ G : Strong.Fixed α, G.ξ = a*B.ξ →
      (∀ x, c*x+y ∈ B.A → x ∈ G.A) →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ z : ℝ, |z| ≤ R₂ → ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (v w : Paths.Field Ω),
      SchemePath D G.scheme γ (μ+ν) X v → SchemePath D G.scheme γ μ Y w →
      let g := fun x => A * f (d*(x-z))
      let lo := ∫ ω, payoff g (Y T ω) ∂Q
      let hi := ∫ ω, payoff g (X T ω) ∂Q
      0 ≤ lo-hi ∧
      ((mass ν < (T:ℝ)^(powerIndex α γ + 1/2) →
          ∀ P : Terminal, SchemeTerminal.{u} (ofFixed G) γ T P →
            SmallProduct P (A*L) ((T:ℝ)^(powerIndex α γ + 1/2))) →
        lo-hi ≤ lo * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε)) := by
  obtain ⟨C,hC,H⟩ := short_ordinary_paths.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht f L hf hf' a c A d R₁ R₂ ha hc hA hd hR₁ ε he
  let S := {g | ∃ b : ℝ, |b| ≤ R₂ ∧ g = fun x => A * f (d*(x-b))}
  obtain ⟨hS,hdec⟩ := scaled_translate_decay (B := R₂) hf hf' hA hd
  obtain ⟨ξ₀,R,hξ₀,hR,h⟩ := H T ht S (A*L) hS hdec ε he
  refine ⟨ξ₀/a,c*R+R₁,by positivity,by positivity,?_⟩
  intro B hξ hB y hy G hG heq Ω m Q ip F iF jF D z hz
  have hξ' : G.ξ ≤ ξ₀ := by
    rw [hG,mul_comm]
    exact (le_div_iff₀ ha).mp hξ
  have hr : Icc (-R) R ⊆ G.A := by
    intro x hx
    apply heq
    apply hB
    apply abs_le.mp
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hc]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hc.le) hy
  exact h G hξ' hr Ω Q F D _ ⟨z,hz,rfl⟩

end Unified.Laplace30
