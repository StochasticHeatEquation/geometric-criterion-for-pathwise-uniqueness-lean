import Unified.DotTakeover.StableFinal
import Unified.DotTakeover.NGL.Density
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.DotTakeover.StoppedShapeUnified
open Unified.Theory09 Unified.NGL
open Unified.DotTakeover.ShapeGenerator Unified.DotTakeover.ShapeTransform

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω]

/-- The two original power-noise solution clauses on the same actual state
space. The stable branch uses the original compensated equation; its
local-cost equivalent is proved in BridgeSolution. -/
inductive PowerData (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
    (γ : ℝ) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω) : Type u where
  | gaussian (W : WhiteNoise P F) (S : Gaussian.Solution W γ μ X u)
  | stable (a : Stable.Index) (D : Stable.MarkedPRM a P F) (S : Stable.Solution D γ μ X u)

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

def alpha (S : PowerData P F γ μ X u) : ℝ :=
  match S with
  | .gaussian _ _ => 2
  | .stable a _ _ => a.val

def generator (S : PowerData P F γ μ X u) (x₀ β : ℝ)
    (p : Polynomial ℝ) (i : Fin 4) (c h k x : ℝ) : Ω × ℝ → ℝ :=
  match S with
  | .gaussian _ _ => NGL.generator X u γ x₀ β p i c h k x
  | .stable a _ _ => StableFinal.generator a X u γ x₀ β p i c h k x

def densityGenerator (S : PowerData P F γ μ X u) (x₀ β : ℝ)
    (p : Polynomial ℝ) (i : Fin 4) (c h k x : ℝ) (v : Ω × ℝ) :=
  densityHeat X u (Bsharp x₀ β p) i c h k x v +
    match S with
    | .gaussian _ _ => ∫ y, rate u (2*γ) (v,y) * densitySecond u x₀ β p c h k x i (v,y)
    | .stable a _ _ => ∫ y, rate u (a.val*γ) (v,y) *
        (∫ b, densityRemainder u x₀ β p c h k x i ((v,y),b) ∂Stable.marks a)


/-- Original stopped-shape-generator lemma, with actual Gaussian/stable
branch and common cap, exact normalized weighted law including zero mass,
all four tests, and actual stopped expectation. -/
theorem stopped_shape_generator (S : PowerData P F γ μ X u)
    (A : ℝ) (hA : 0 < A) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u A (alpha S * γ) n T t
    let V := value (Bsharp x₀ β p) i c h k x
    let Y := fun ω => V (X (endTime σ t ω) ω)
    let Y₀ := fun ω => V (X 0 ω)
    let G := generator S x₀ β p i c h k x
    let I := fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), G (ω,s)
    Integrable Y P ∧ Integrable Y₀ P ∧ Integrable G (stopped P σ) ∧ Integrable I P ∧
      (∫ ω, Y ω ∂P) - (∫ ω, Y₀ ω ∂P) = ∫ ω, I ω ∂P := by
  cases S with
  | gaussian W S =>
    exact NGL.gaussian_stopped_shape_generator S hA hn T t hh hc k x hx hβ p i
  | stable a D S =>
    exact StableFinal.stable_stopped_shape_generator S.toLocal A hA hn T t hh hc k x hx hβ p i

theorem generator_density (S : PowerData P F γ μ X u)
    (A : ℝ) (hA : 0 < A) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u A (alpha S*γ) n T t
    generator S x₀ β p i c h k x =ᵐ[stopped P σ] densityGenerator S x₀ β p i c h k x := by
  cases S with
  | gaussian W S =>
    exact NGL.generator_density S hA hn T t hh c k x hx hβ p i
  | stable a D S =>
    exact StableFinal.generator_density S.toLocal A hA hn T t hh c k x hx hβ p i

#print axioms stopped_shape_generator
#print axioms generator_density
end Unified.DotTakeover.StoppedShapeUnified
