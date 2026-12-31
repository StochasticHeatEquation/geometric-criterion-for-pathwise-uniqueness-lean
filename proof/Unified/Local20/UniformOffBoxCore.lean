import Unified.Local18.WeakHeightLowWindow
import Unified.Local20.UniformOffBoxWeight
import Unified.Local20.UniformOffBoxClock

/-! Two arbitrary actual power starts in the same filtered probability
space, with different initial states allowed. A single global constant
and one box threshold work for both sides and every physical window. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v
variable {K : Law} {α γ C H B A₁ A₂ : ℝ}

def GeneralWindowResidual {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (I₁ I₂ R : Ω → ℝ × ℝ → ℝ) (γ H B : ℝ) : Prop :=
  Measurable (Function.uncurry R) ∧
  ∀ᵐ p ∂P.prod slab, |R p.1 p.2| ≤ B ∧ |R p.1 p.2| ≤ |I₁ p.1 p.2-I₂ p.1 p.2|^γ ∧
    ((H < I₁ p.1 p.2 ∨ H < I₂ p.1 p.2) → R p.1 p.2 = 0)

def WindowOffConclusion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Paths.Process Ω) (k h s x : ℝ) (E : Ω → ℝ)
    (C ε L₀ : ℝ) : Prop :=
  ∀ᵐ w ∂P, max (E w) 0 ≤ C*startWeight X k h s x w ∧
    max (E w) 0 ≤ C*startWeight Y k h s x w ∧
    ∀ L : ℝ, L₀ ≤ L →
      (¬ inBox L (startState X k h s x w) → max (E w) 0 ≤ ε*startWeight X k h s x w) ∧
      (¬ inBox L (startState Y k h s x w) → max (E w) 0 ≤ ε*startWeight Y k h s x w)

theorem uniform_off_box_error_mixed (actual : actualLaw.{v} K α γ)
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
        (∀ᵐ w ∂P, E w ≤ A₁*min (mixedMoment (startState X (powerIndex α γ) h s x w))
          (mixedMoment (startState Y (powerIndex α γ) h s x w))) →
        (∀ᵐ w ∂P, E w ≤ A₂ * (P[slabIntegral (generalIntensity α R) |
          F (s-400*h).toNNReal] w)^(1/α)) →
        WindowOffConclusion P X Y (powerIndex α γ) h s x E C' ε L₀ := by
  let k := powerIndex α γ
  obtain ⟨A,pA,lo⟩ := actual_height_window actual ha hg hg' hc hH bands
  let C₀ := clockDecayConstant α B A
  have pC₀ : 0 < C₀ := clockDecayConstant_pos hB pA.le
  let B₀ := A₂*C₀^(1/α)
  have pB₀ : 0 < B₀ := by unfold B₀; positivity
  obtain ⟨C',pC',global,tail⟩ := mixed_to_wide_uniform p₁ pB₀
  refine ⟨C',pC',?_⟩
  intro ε pε
  obtain ⟨L₀,pL₀,tail'⟩ := tail ε pε
  refine ⟨L₀,pL₀,?_⟩
  intro Ω m P prob F μ₁ μ₂ X Y u v px py tx ty h s x hh hu hs R E cap past mix clk
  let N₁ := startState X k h s x
  let N₂ := startState Y k h s x
  let I₁ := zoomHeight u h k s x
  let I₂ := zoomHeight v h k s x
  let t := (s-400*h).toNNReal
  let G := generalIntensity α R
  have c₁ : ∀ᵐ p ∂P.prod slab, |R p.1 p.2| ≤ B ∧
      (H < I₁ p.1 p.2 → R p.1 p.2 = 0) :=
    cap.2.mono fun p hp => ⟨hp.1,fun e => hp.2.2 (Or.inl e)⟩
  have c₂ : ∀ᵐ p ∂P.prod slab, |R p.1 p.2| ≤ B ∧
      (H < I₂ p.1 p.2 → R p.1 p.2 = 0) :=
    cap.2.mono fun p hp => ⟨hp.1,fun e => hp.2.2 (Or.inr e)⟩
  have d₁ := general_clock_decay (F := F) (t := t) pA ha ha' hB N₁ I₁ R
    (startMeas px k h s x) (zoomHeightMeasurable px.predictable h k s x) cap.1 c₁
    (lo px tx h s x hh hs)
  have d₂ := general_clock_decay (F := F) (t := t) pA ha ha' hB N₂ I₂ R
    (startMeas py k h s x) (zoomHeightMeasurable py.predictable h k s x) cap.1 c₂
    (lo py ty h s x hh hs)
  have non : 0 ≤ᵐ[P] P[slabIntegral G | F t] := condExp_nonneg (m := F t)
    (ae_of_all _ fun w => integral_nonneg fun z =>
      mul_nonneg (Real.rpow_nonneg (heatKernel_nonneg _ _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  have root_bound (N : FM) (q e : ℝ) (pq : 0 ≤ q) (he : e ≤ A₂*q^(1/α))
      (hd : q ≤ C₀*(1+heatMoment N 1)^(-10*α)) :
      max e 0 ≤ B₀*(1+heatMoment N 1)^(-10:ℝ) := by
    have h := (max_le he (by positivity : 0 ≤ A₂*q^(1/α))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pq hd (by positivity : 0 ≤ 1/α)) p₂.le)
    rw [Real.mul_rpow pC₀.le (Real.rpow_nonneg (add_nonneg zero_le_one (heatMomentNonneg N 1)) _),
      ← Real.rpow_mul (add_nonneg zero_le_one (heatMomentNonneg N 1)),
      show -10*α*(1/α) = (-10:ℝ) by field_simp, ← mul_assoc] at h
    exact h
  filter_upwards [d₁,d₂,non,mix,clk] with w e₁ e₂ pn mw cw
  have m₁ : max (E w) 0 ≤ A₁*mixedMoment (N₁ w) :=
    max_le (mw.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) p₁.le))
      (mul_nonneg p₁.le (mixedNonneg _))
  have m₂ : max (E w) 0 ≤ A₁*mixedMoment (N₂ w) :=
    max_le (mw.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) p₁.le))
      (mul_nonneg p₁.le (mixedNonneg _))
  have e₁' := root_bound (N₁ w) _ _ pn cw e₁
  have e₂' := root_bound (N₂ w) _ _ pn cw e₂
  rw [startWeight_eq,startWeight_eq]
  exact ⟨global _ _ m₁ e₁',global _ _ m₂ e₂',
    fun L hL => ⟨tail' L hL _ _ m₁ e₁',tail' L hL _ _ m₂ e₂'⟩⟩

end Unified.Local18
#print axioms Unified.Local18.uniform_off_box_error_mixed
