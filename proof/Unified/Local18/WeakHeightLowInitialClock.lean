import Unified.Local18.WeakHeightLowRandomCap
import Unified.Local18.WeakHeightLowInitialMajorant

/-! Literal capped-height-clock on Q=(0,1)×R, at the initial
subfield (not necessarily the whole F_0). R is a general measurable
bounded residual; the scalar E need not be nonnegative. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v

def initialClockSlab : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0:ℝ) 1)).prod (volume : Measure ℝ)

theorem initialClockSlab_eq : initialClockSlab = slab := by
  unfold initialClockSlab slab slabTime
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]

def initialClock {Ω : Type*} (α : ℝ) (R : Ω → ℝ × ℝ → ℝ) (w : Ω) : ℝ :=
  ∫ z, heatKernel (4-2*z.1) z.2 ^ α * |R w z|^α ∂initialClockSlab

theorem initialClock_eq {Ω : Type*} (α : ℝ) (R : Ω → ℝ × ℝ → ℝ) :
    initialClock α R = slabIntegral (initialMajorantIntensity α R) := by
  funext w
  unfold initialClock slabIntegral initialMajorantIntensity
  rw [initialClockSlab_eq]

def InitialCapResidual {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (u : Paths.Field Ω) (R : Ω → ℝ × ℝ → ℝ) (H B : ℝ) : Prop :=
  Measurable (Function.uncurry R) ∧
    ∀ᵐ p ∂P.prod initialClockSlab, |R p.1 p.2| ≤ B ∧
      (H < initialHeight u p.1 p.2 → R p.1 p.2 = 0)

theorem capped_height_clock {K : Law} {α γ H B C₁ : ℝ}
    (actual : actualLaw.{0} K α γ) (ha : 1 < α) (ha' : α ≤ 2)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (pC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
      {ξ : Ω → FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
      A ≤ F 0 → Measurable[A] ξ → Shift.RandomPaths P F α ξ X u →
      InitialStateProjection (A := A) P X ξ K →
      ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        InitialCapResidual P u R H B → Measurable[A] E →
        (∀ᵐ w ∂P, E w ≤ C₁ * P[initialClock α R | A] w ^ (1/α)) →
        ∀ᵐ w ∂P, max (E w) 0 ≤ C*(1+heatMoment (ξ w) 1)^(-10:ℝ) := by
  obtain ⟨A₀,pA₀,lo⟩ := initial_low_height actual ha hH
  let C₀ := initialClockDecayConstant α B A₀
  have pC₀ : 0 < C₀ := initialClockDecayConstant_pos hB pA₀.le
  let C := C₁*C₀^(1/α)
  have pC : 0 < C := by unfold C; positivity
  refine ⟨C,pC,?_⟩
  intro Ω A m P prob F ξ X u hA hξ path proj R E cap past clk
  let G := initialMajorantIntensity α R
  have cap' := cap.2
  rw [initialClockSlab_eq] at cap'
  have d := initial_general_clock_decay
    (F := Filtration.const ℝ≥0 A (hA.trans (F.le 0))) (t := 0)
    pA₀ ha ha' hB ξ (initialHeight u) R hξ (initialHeight_meas path.predictable)
    cap.1 cap' (lo hA path proj)
  rw [initialClock_eq] at clk
  have non : 0 ≤ᵐ[P] P[slabIntegral G | A] := condExp_nonneg (m := A)
    (ae_of_all _ fun w => integral_nonneg fun z =>
      mul_nonneg (Real.rpow_nonneg (heatKernel_nonneg _ _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  filter_upwards [d,non,clk] with w dw pw cw
  have hn : 0 ≤ 1+heatMoment (ξ w) 1 := add_nonneg zero_le_one (heatMomentNonneg _ _)
  have h := (max_le cw (mul_nonneg pC₁.le (Real.rpow_nonneg pw _))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pw dw (by positivity : 0 ≤ 1/α)) pC₁.le)
  rw [Real.mul_rpow pC₀.le (Real.rpow_nonneg hn _),← Real.rpow_mul hn,
    show -10*α*(1/α) = (-10:ℝ) by field_simp,← mul_assoc] at h
  exact h

theorem white_capped_height_clock {γ H B C₁ : ℝ}
    (hg : 1/2 ≤ γ ∧ γ < 1) (hH : 0 ≤ H) (hB : 0 ≤ B) (pC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
      [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
      {ξ : Ω → FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
      A ≤ F 0 → Measurable[A] ξ → Shift.WhiteEvolution W γ ξ X u →
      ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        InitialCapResidual P u R H B → Measurable[A] E →
        (∀ᵐ w ∂P, E w ≤ C₁ * P[initialClock 2 R | A] w ^ (1/2:ℝ)) →
        ∀ᵐ w ∂P, max (E w) 0 ≤ C*(1+heatMoment (ξ w) 1)^(-10:ℝ) := by
  obtain ⟨C,pC,bd⟩ := capped_height_clock (white_actual_zero_universe hg)
    (by norm_num) le_rfl hH hB pC₁
  refine ⟨C,pC,?_⟩
  intro Ω A m P prob F rc co W ξ X u hA hξ sol
  exact bd hA hξ sol.paths (fun t f hf hi => white_random_state_projection hA hξ sol t hf hi)

theorem jump_capped_height_clock {a : Stable.Index} {γ H B C₁ : ℝ}
    (hg : 1/a.val ≤ γ ∧ γ < 1) (hH : 0 ≤ H) (hB : 0 ≤ B) (pC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
      [F.IsRightContinuous] [F.IsComplete P] {D : Stable.MarkedPRM a P F}
      {ξ : Ω → FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
      A ≤ F 0 → Measurable[A] ξ → Shift.JumpEvolution D γ ξ X u →
      ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        InitialCapResidual P u R H B → Measurable[A] E →
        (∀ᵐ w ∂P, E w ≤ C₁ * P[initialClock a.val R | A] w ^ (1/a.val)) →
        ∀ᵐ w ∂P, max (E w) 0 ≤ C*(1+heatMoment (ξ w) 1)^(-10:ℝ) := by
  obtain ⟨C,pC,bd⟩ := capped_height_clock (jump_actual_zero_universe (a:=a) hg)
    a.property.1 a.property.2.le hH hB pC₁
  refine ⟨C,pC,?_⟩
  intro Ω A m P prob F rc co D ξ X u hA hξ sol
  exact bd hA hξ sol.paths (fun t f hf hi => jump_random_state_projection hA hξ sol t hf hi)

end Unified.Local18
#print axioms Unified.Local18.capped_height_clock
#print axioms Unified.Local18.white_capped_height_clock
#print axioms Unified.Local18.jump_capped_height_clock
#check @Unified.Local18.white_capped_height_clock
#check @Unified.Local18.jump_capped_height_clock
