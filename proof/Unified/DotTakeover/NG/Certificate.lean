import Unified.DotTakeover.ShapeTransform
import Unified.DotTakeover.NG.Stopped
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

open Unified.DotTakeover.ShapeTransform
open Polynomial

variable {x₀ β : ℝ}

/-- Direct instantiation from the original certificate parameters. -/
theorem certificate_four (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : a ≤ h) (c k x : ℝ)
    (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (p : Polynomial ℝ) {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (i : Fin 4) :
    let B := Bsharp x₀ β p
    let V := shapeValue B i c h k x K
    Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t V
      (shapeHeat B i c h k x K) (rightSecond V) := by
  obtain ⟨hc,hm,hi,_⟩ := Bsharp_regular hx₀ hβ p
  exact gaussian_four S ha hn T t hh c k x hc hm hi hk i

open scoped ContDiff in
theorem certificate_family (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : a ≤ h) (c k x : ℝ)
    (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (p : Polynomial ℝ) {G : NTA.Field2} (hg : ContDiff ℝ ∞ G)
    (hu : ∀ z, |G z| ≤ 1) (hb : NTA.BoundedDerivatives G) :
    let B := Bsharp x₀ β p
    ∃ K : ℕ → NTA.Kernel, NTA.Approximation (NTA.heat h x) G K ∧
      (let U := fun j => weightedKernel h k x (K j)
       let V := weightedKernel h k x (fun y z => G (y,z))
       TendstoUniformly (fun j (p : NTA.Plane) => slot (U j) p.1 p.2)
         (fun p => slot V p.1 p.2) atTop ∧
       TendstoUniformly (fun j (p : NTA.Plane) => slot (fun y z => U j z y) p.1 p.2)
         (fun p => slot (fun y z => V z y) p.1 p.2) atTop) ∧
      ∀ j (i : Fin 4),
        let V := shapeValue B i c h k x (K j)
        Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t V
          (shapeHeat B i c h k x (K j)) (rightSecond V) := by
  obtain ⟨hc,hm,hi,_⟩ := Bsharp_regular hx₀ hβ p
  exact gaussian_tensor_family S ha hn T t hh c k x hc hm hi hg hu hb

#print axioms certificate_four
#print axioms certificate_family
end Unified.NG
