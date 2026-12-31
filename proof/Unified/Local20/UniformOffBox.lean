import Unified.Local20.UniformOffBoxCore

open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v
variable {K : Law} {α γ C H B A₁ A₂ : ℝ}

theorem uniform_off_box_error (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 0 ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (p₁ : 0 < A₁) (p₂ : 0 < A₂)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (K 1 ν) ν (powerIndex α γ) 0 γ C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} {μ₁ μ₂ : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      Paths.PathData P F α μ₁ X u → Paths.PathData P F α μ₂ Y v →
      (∀ t, Shift.Transition P F X t (K t)) → (∀ t, Shift.Transition P F Y t (K t)) →
      ∀ h s x : ℝ, 0 < h → h ≤ 1 → 400*h < s → ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        GeneralWindowResidual P (zoomHeight u h (powerIndex α γ) s x)
          (zoomHeight v h (powerIndex α γ) s x) R γ H B →
        Measurable[F (s-400*h).toNNReal] E →
        (∀ᵐ w ∂P, E w ≤ A₁*min (windowHeatSup (startState X (powerIndex α γ) h s x w))
          (windowHeatSup (startState Y (powerIndex α γ) h s x w))) →
        (∀ᵐ w ∂P, E w ≤ A₂ * (P[slabIntegral (generalIntensity α R) |
          F (s-400*h).toNNReal] w)^(1/α)) →
        WindowOffConclusion P X Y (powerIndex α γ) h s x E C' ε L₀ := by
  obtain ⟨C',pC',h⟩ := uniform_off_box_error_mixed actual ha ha' hg hg' hc hH hB
    (mul_pos p₁ mixedFactorPos) p₂ bands
  refine ⟨C',pC',?_⟩
  intro ε pε
  obtain ⟨L₀,pL₀,k⟩ := h ε pε
  refine ⟨L₀,pL₀,?_⟩
  intro Ω m P prob F μ₁ μ₂ X Y u v px py tx ty h s x hh hu hs R E cap past sup clk
  refine k px py tx ty h s x hh hu hs R E cap past ?_ clk
  filter_upwards [sup] with w hw
  refine hw.trans ?_
  calc
    A₁ * min (windowHeatSup (startState X (powerIndex α γ) h s x w))
        (windowHeatSup (startState Y (powerIndex α γ) h s x w)) ≤
      A₁ * min (mixedFactor*mixedMoment (startState X (powerIndex α γ) h s x w))
        (mixedFactor*mixedMoment (startState Y (powerIndex α γ) h s x w)) :=
      mul_le_mul_of_nonneg_left (min_le_min (windowHeatSup_le _) (windowHeatSup_le _)) p₁.le
    _ = (A₁*mixedFactor)*min (mixedMoment (startState X (powerIndex α γ) h s x w))
        (mixedMoment (startState Y (powerIndex α γ) h s x w)) := by
      rw [← mul_min_of_nonneg _ _ mixedFactorPos.le,mul_assoc]

end Unified.Local18
#print axioms Unified.Local18.uniform_off_box_error
#check @Unified.Local18.uniform_off_box_error
