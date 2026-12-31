import Unified.Local20.UniformOffBox
import Unified.Local20.UniformOffBoxInput

open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v
variable {K : Law} {α γ C H B A₁ A₂ : ℝ}
theorem white_uniform_off_box_error (hg : 1/2 ≤ γ ∧ γ < 1)
    (hc : 0 ≤ C) (hH : 0 ≤ H) (hB : 0 ≤ B) (p₁ : 0 < A₁) (p₂ : 0 < A₂)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (Shift.whiteKernel.{v} hg 1 ν) ν (powerIndex 2 γ) 0 γ C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} {μ₁ μ₂ : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      [F.IsRightContinuous] [F.IsComplete P] { W : WhiteNoise P F },
      μ₁ ≠ 0 → μ₂ ≠ 0 → Gaussian.WeakSolution W γ μ₁ X u → Gaussian.WeakSolution W γ μ₂ Y v →
      ∀ h s x : ℝ, 0 < h → h ≤ 1 → 400*h < s → ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        GeneralWindowResidual P (zoomHeight u h (powerIndex 2 γ) s x)
          (zoomHeight v h (powerIndex 2 γ) s x) R γ H B →
        Measurable[F (s-400*h).toNNReal] E →
        (∀ᵐ w ∂P, E w ≤ A₁*min (windowHeatSup (startState X (powerIndex 2 γ) h s x w))
          (windowHeatSup (startState Y (powerIndex 2 γ) h s x w))) →
        (∀ᵐ w ∂P, E w ≤ A₂ * (P[slabIntegral (generalIntensity 2 R) |
          F (s-400*h).toNNReal] w)^(1/2:ℝ)) →
        WindowOffConclusion P X Y (powerIndex 2 γ) h s x E C' ε L₀ := by
  obtain ⟨C',pC',h⟩ := uniform_off_box_error (white_actual_law.{v} hg) (by norm_num) le_rfl (by linarith [hg.1]) hg.2 hc hH hB p₁ p₂ bands
  refine ⟨C',pC',?_⟩
  intro ε pε
  obtain ⟨L₀,pL₀,k⟩ := h ε pε
  refine ⟨L₀,pL₀,?_⟩
  intro Ω m P prob F μ₁ μ₂ X Y u v rc co W hx hy sx sy
  have px := white_weak_heat hx sx
  have py := white_weak_heat hy sy
  exact k px.1 py.1 px.2.2.1 py.2.2.1

theorem jump_uniform_off_box_error {a : Stable.Index} (hg : 1/a.val ≤ γ ∧ γ < 1)
    (hc : 0 ≤ C) (hH : 0 ≤ H) (hB : 0 ≤ B) (p₁ : 0 < A₁) (p₂ : 0 < A₂)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (Shift.jumpKernel.{v} (b:=a) hg 1 ν) ν (powerIndex a.val γ) 0 γ C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} {μ₁ μ₂ : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      [F.IsRightContinuous] [F.IsComplete P] { D : Stable.MarkedPRM a P F },
      μ₁ ≠ 0 → μ₂ ≠ 0 → Stable.LocalWeakSolution D γ μ₁ X u → Stable.LocalWeakSolution D γ μ₂ Y v →
      ∀ h s x : ℝ, 0 < h → h ≤ 1 → 400*h < s → ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        GeneralWindowResidual P (zoomHeight u h (powerIndex a.val γ) s x)
          (zoomHeight v h (powerIndex a.val γ) s x) R γ H B →
        Measurable[F (s-400*h).toNNReal] E →
        (∀ᵐ w ∂P, E w ≤ A₁*min (windowHeatSup (startState X (powerIndex a.val γ) h s x w))
          (windowHeatSup (startState Y (powerIndex a.val γ) h s x w))) →
        (∀ᵐ w ∂P, E w ≤ A₂ * (P[slabIntegral (generalIntensity a.val R) |
          F (s-400*h).toNNReal] w)^(1/a.val)) →
        WindowOffConclusion P X Y (powerIndex a.val γ) h s x E C' ε L₀ := by
  obtain ⟨C',pC',h⟩ := uniform_off_box_error (jump_actual_law.{v} (a:=a) hg) a.property.1 a.property.2.le ((one_div_nonneg.mpr (zero_le_one.trans a.property.1.le)).trans hg.1) hg.2 hc hH hB p₁ p₂ bands
  refine ⟨C',pC',?_⟩
  intro ε pε
  obtain ⟨L₀,pL₀,k⟩ := h ε pε
  refine ⟨L₀,pL₀,?_⟩
  intro Ω m P prob F μ₁ μ₂ X Y u v rc co W hx hy sx sy
  have px := jump_weak_heat hx sx
  have py := jump_weak_heat hy sy
  exact k px.1 py.1 px.2.2.1 py.2.2.1

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

theorem section_uniform_off_input (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (K 1 ν) ν (powerIndex α γ) 0 γ C)
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (tx : ∀ t, Shift.Transition P F X t (K t)) (ty : ∀ t, Shift.Transition P F Y t (K t))
    {b : ℝ} (hb : 0 < b)
    (mx : firstMomentInput P F X u) (my : firstMomentInput P F Y v)
    (lin : linearInput P F X Y u v α γ b (powerIndex α γ))
    (clk : clockInput P F u v α γ b (powerIndex α γ)
      (sectionError P F X Y u v (powerIndex α γ))) :
    offInput P X (powerIndex α γ) (sectionError P F X Y u v (powerIndex α γ)) ∧
      offInput P Y (powerIndex α γ) (sectionError P F X Y u v (powerIndex α γ)) := by
  exact secant_uniform_off_input actual ha ha' hg hg' hc bands px py tx ty hb
    (fun n s x => stronglyMeasurable_condExp.measurable) clk (bothMixedBounds px py mx my lin)

end Unified.Local18
#print axioms Unified.Local18.white_uniform_off_box_error
#print axioms Unified.Local18.jump_uniform_off_box_error
#print axioms Unified.Local18.section_uniform_off_input
