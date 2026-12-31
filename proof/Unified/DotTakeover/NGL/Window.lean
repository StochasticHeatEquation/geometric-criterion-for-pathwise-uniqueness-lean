import Unified.DotTakeover.NGL.Actual
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {n : ℕ} {T t : ℝ≥0} [F.IsRightContinuous] [F.IsComplete P]

def generator (X : Paths.Process Ω) (u : Paths.Field Ω) (γ x₀ β : ℝ) (p : Polynomial ℝ)
    (i : Fin 4) (c h k x : ℝ) (v : Ω × ℝ) :=
  physicalHeat X u (Bsharp x₀ β p) i c h k x v +
    ∫ y, covariance X u γ x₀ β p i c h k x (v,y)

/-- All four Gaussian tests, with the initial expectation, the common stop, and the
actual integral up to the stopped time. The heat scale only needs its lower bound. -/
theorem gaussian_stopped_shape_generator (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u a (2*γ) n T t
    let V := value (Bsharp x₀ β p) i c h k x
    let Y := fun ω => V (X (endTime σ t ω) ω)
    let Y₀ := fun ω => V (X 0 ω)
    let G := generator X u γ x₀ β p i c h k x
    let I := fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), G (ω,s)
    Integrable Y P ∧ Integrable Y₀ P ∧ Integrable G (stopped P σ) ∧ Integrable I P ∧
      (∫ ω, Y ω ∂P) - (∫ ω, Y₀ ω ∂P) = ∫ ω, I ω ∂P := by
  intro σ V Y Y₀ G I
  let ν := stopped P σ
  let H := physicalHeat X u (Bsharp x₀ β p) i c h k x
  let J := covariance X u γ x₀ β p i c h k x
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha (2*γ) n T t
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  have : IsFiniteMeasure ν := stopped_finite hσ ht
  obtain ⟨hy,hh',hj,he⟩ := gaussian_physical S ha hn T t hh hc k x hx hβ p i
  have hi : Integrable (fun v => ∫ y, J (v,y)) ν := hj.integral_prod_left
  have hg : Integrable G ν := hh'.add hi
  obtain ⟨hI,he'⟩ := stopped_fubini hσ ht hg
  have hz : Y₀ =ᵐ[P] fun _ => V μ := S.paths.initial.mono fun _ hω => congrArg V hω
  refine ⟨hy,(integrable_const _).congr hz.symm,hg,hI,?_⟩
  rw [integral_congr_ae hz,integral_const,probReal_univ,one_smul]
  refine he.trans (Eq.trans ?_ he'.symm)
  change _ = ∫ v, H v + (∫ y, J (v,y)) ∂ν
  rw [integral_add hh' hi,integral_prod J hj]

#print axioms gaussian_stopped_shape_generator
end Unified.NGL
