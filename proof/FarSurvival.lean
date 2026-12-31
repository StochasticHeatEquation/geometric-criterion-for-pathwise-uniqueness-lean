import FarRectangle
import Mathlib.Probability.BrownianMotion.Basic
open ProbabilityTheory
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

-- Deterministic schedule, actual Brownian survival with both endpoints.
structure Schedule (Ξ : Type*) [MeasurableSpace Ξ] (Q : Measure Ξ)
    (W : ℝ≥0 → Ξ → ℝ) (t : ℝ≥0) (x : ℝ) (J : ℝ≥0 → Set ℝ) : Prop where
  brownian : IsBrownianReal W Q
  balls : ∀ r ∈ Icc t 2, ∃ ρ > (0:ℝ), J r = {z | |z-x| < ρ}
  event : ∀ v ∈ Icc t 2, ∀ r ∈ Icc t v, ∀ y : ℝ,
    MeasurableSet {z | ∀ u ∈ Icc r v, y + W (u-r) z ∈ J u}
  borel : ∀ v ∈ Icc t 2, ∀ r ∈ Icc t v,
    Measurable (fun y : ℝ => Q.real {z | ∀ u ∈ Icc r v, y + W (u-r) z ∈ J u})

def survival {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    (W : ℝ≥0 → Ξ → ℝ) (J : ℝ≥0 → Set ℝ) (r v : ℝ≥0) (y : ℝ) :=
  Q.real {z | ∀ u ∈ Icc r v, y + W (u-r) z ∈ J u}

structure Realizes (e : Label P F q H a K C c h)
    {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    (W : ℝ≥0 → Ξ → ℝ) (μ : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop where
  schedule : Schedule Ξ Q W e.t e.x e.J
  support : ∀ r ∈ Icc e.t 2, ∀ᵐ z ∂P, (μ r z : Measure ℝ) (e.J r)ᶜ = 0
  actualMass : ∀ r ∈ Icc e.t 2, ∀ᵐ z ∂P, e.mass r z = (μ r z : Measure ℝ).real univ
  actualPair : ∀ v ∈ Icc e.t 2, ∀ r ∈ Icc e.t v, ∀ᵐ z ∂P,
    e.X v r z = ∫ y, survival Q W e.J r v y ∂(μ r z : Measure ℝ)
  successProb : condLExp (F e.t) P (pos e.I) ≤ᵐ[P] fun _ => ENNReal.ofReal (C*h^a)

theorem survival_diag {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] {W : ℝ≥0 → Ξ → ℝ} (hw : IsBrownianReal W Q)
    (J : ℝ≥0 → Set ℝ) (v : ℝ≥0) (y : ℝ) :
    survival Q W J v v y = (J v).indicator (fun _ => (1:ℝ)) y := by
  classical
  have eq : {z | ∀ u ∈ Icc v v, y + W (u-v) z ∈ J u} =ᵐ[Q]
      {z : Ξ | y ∈ J v} := by
    filter_upwards [hw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with z hz
    simp [hz]
  unfold survival Measure.real
  rw [measure_congr eq]
  by_cases hy : y ∈ J v <;> simp [hy]

#print axioms survival_diag
end FarPair
