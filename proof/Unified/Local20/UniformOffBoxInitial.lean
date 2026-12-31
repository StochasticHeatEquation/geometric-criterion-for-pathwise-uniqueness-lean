import Unified.Local18.WeakHeightLowInitialClock
import Unified.Local20.UniformOffBoxWeight

/-! Literal local-error-off-box with different random initial measures,
at the same arbitrary initial subfield. The SAME residual is used for
the two capped-clock estimates, no joint law of two noises is assumed. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v

def InitialTwoCapResidual {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (u v : Paths.Field Ω) (R : Ω → ℝ × ℝ → ℝ) (γ H B : ℝ) : Prop :=
  Measurable (Function.uncurry R) ∧
  ∀ᵐ p ∂P.prod initialClockSlab, |R p.1 p.2| ≤ B ∧
    |R p.1 p.2| ≤ |initialHeight u p.1 p.2 - initialHeight v p.1 p.2|^γ ∧
    ((H < initialHeight u p.1 p.2 ∨ H < initialHeight v p.1 p.2) → R p.1 p.2 = 0)

def InitialOffBoxConclusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₁ ξ₂ : Ω → FM) (E : Ω → ℝ) (C ε L₀ : ℝ) : Prop :=
  ∀ᵐ w ∂P, max (E w) 0 ≤ C*wide (256*402) (ξ₁ w) ∧
    max (E w) 0 ≤ C*wide (256*402) (ξ₂ w) ∧
    ∀ L : ℝ, L₀ ≤ L →
      (¬ inBox L (ξ₁ w) → max (E w) 0 ≤ ε*wide (256*402) (ξ₁ w)) ∧
      (¬ inBox L (ξ₂ w) → max (E w) 0 ≤ ε*wide (256*402) (ξ₂ w))

theorem initial_uniform_off_box_error {K : Law} {α γ H B A₁ A₂ : ℝ}
    (actual : actualLaw.{0} K α γ) (ha : 1 < α) (ha' : α ≤ 2)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (p₁ : 0 < A₁) (p₂ : 0 < A₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {Ω : Type v} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
      {ξ₁ ξ₂ : Ω → FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      A ≤ F 0 → Measurable[A] ξ₁ → Measurable[A] ξ₂ →
      Shift.RandomPaths P F α ξ₁ X u → Shift.RandomPaths P F α ξ₂ Y v →
      InitialStateProjection (A := A) P X ξ₁ K → InitialStateProjection (A := A) P Y ξ₂ K →
      ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        InitialTwoCapResidual P u v R γ H B → Measurable[A] E →
        (∀ᵐ w ∂P, E w ≤ A₁*min (windowHeatSup (ξ₁ w)) (windowHeatSup (ξ₂ w))) →
        (∀ᵐ w ∂P, E w ≤ A₂*P[initialClock α R | A] w^(1/α)) →
        InitialOffBoxConclusion P ξ₁ ξ₂ E C ε L₀ := by
  obtain ⟨D,pD,cap⟩ := capped_height_clock actual ha ha' hH hB p₂
  obtain ⟨C,pC,g,t⟩ := mixed_to_wide_uniform (mul_pos p₁ mixedFactorPos) pD
  refine ⟨C,pC,?_⟩
  intro ε pε
  obtain ⟨L₀,pL₀,tail⟩ := t ε pε
  refine ⟨L₀,pL₀,?_⟩
  intro Ω A m P prob F ξ₁ ξ₂ X Y u v hA hξ₁ hξ₂ px py pr₁ pr₂ R E res past heat clk
  have c₁ : InitialCapResidual P u R H B :=
    ⟨res.1,res.2.mono fun p hp => ⟨hp.1,fun e => hp.2.2 (Or.inl e)⟩⟩
  have c₂ : InitialCapResidual P v R H B :=
    ⟨res.1,res.2.mono fun p hp => ⟨hp.1,fun e => hp.2.2 (Or.inr e)⟩⟩
  have d₁ := cap hA hξ₁ px pr₁ R E c₁ past clk
  have d₂ := cap hA hξ₂ py pr₂ R E c₂ past clk
  filter_upwards [d₁,d₂,heat] with w e₁ e₂ hw
  have m₁ : max (E w) 0 ≤ (A₁*mixedFactor)*mixedMoment (ξ₁ w) := by
    apply max_le
    · exact (hw.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) p₁.le)).trans
        ((mul_le_mul_of_nonneg_left (windowHeatSup_le _) p₁.le).trans_eq (by ring))
    · exact mul_nonneg (mul_nonneg p₁.le mixedFactorPos.le) (mixedNonneg _)
  have m₂ : max (E w) 0 ≤ (A₁*mixedFactor)*mixedMoment (ξ₂ w) := by
    apply max_le
    · exact (hw.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) p₁.le)).trans
        ((mul_le_mul_of_nonneg_left (windowHeatSup_le _) p₁.le).trans_eq (by ring))
    · exact mul_nonneg (mul_nonneg p₁.le mixedFactorPos.le) (mixedNonneg _)
  exact ⟨g _ _ m₁ e₁,g _ _ m₂ e₂,fun L hL =>
    ⟨tail L hL _ _ m₁ e₁,tail L hL _ _ m₂ e₂⟩⟩

end Unified.Local18
#print axioms Unified.Local18.initial_uniform_off_box_error
#check @Unified.Local18.initial_uniform_off_box_error
