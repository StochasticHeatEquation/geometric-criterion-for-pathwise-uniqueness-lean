import Unified.DotTakeover.CertificateNoiseLinear14
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.DotTakeover.CertificateNoise14
open Unified.Theory09 Unified.NGL Unified.NG Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform StableCylinder
open Unified.Theory08
variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {FF : Filtration ℝ≥0 m}
  [FF.IsRightContinuous] [FF.IsComplete P] {γ : ℝ} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω}

/-- Signed L18 physical mark generator. The deterministic all-finite-state
identity is precisely adapter A; stochastic integrability is derived. -/
theorem stable_inserted_temporal {a : Unified.Stable.Index} {D : Unified.Stable.MarkedPRM a P FF}
    (S : Unified.Stable.LocalSolution D γ μ X u)
    (A : ℝ) (hA : 0 < A) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (s j w b₀ : Polynomial ℝ)
    (F : Unified.Theory08.Test) (W Q : ℝ → ℝ)
    (hVal : ∀ ρ : FiniteMeasure ℝ, F (∫ r, W r ∂(ρ : Measure ℝ))
      (Unified.Theory08.normalized W Q (ρ : Measure ℝ)) = temporalV x₀ β c h k x s j w b₀ ρ) :
    let ν := stopped P (shapeStop X u A (a.val*γ) n T t)
    let J := fun v : ((Ω × ℝ) × ℝ) × ℝ =>
      rate u (a.val*γ) v.1 * compError
        (inserted F W Q (preState X v.1.1 : Measure ℝ) v.1.2) v.2
    let R := fun v : Ω × ℝ => ∫ y, rate u (a.val*γ) (v,y) *
      levy a (inserted F W Q (preState X v : Measure ℝ) y)
    Integrable J ((ν.prod volume).prod (Unified.Stable.marks a)) ∧
    Integrable R ν ∧
    R =ᵐ[ν] (fun v => StableFinal.jumpRate a X u γ x₀ β s 0 c h k x v +
      StableFinal.jumpRate a X u γ x₀ β j 2 c h k x v +
      StableFinal.jumpRate a X u γ x₀ β w 1 c h k x v -
      StableFinal.jumpRate a X u γ x₀ β b₀ 3 c h k x v) := by
  intro ν J R
  let V := temporalV x₀ β c h k x s j w b₀
  let J' := fun v : ((Ω × ℝ) × ℝ) × ℝ =>
    rate u (a.val*γ) v.1 * physicalRemainder V (preState X v.1.1) v.1.2 v.2
  let R' := fun v : Ω × ℝ => ∫ y, ∫ b, J' ((v,y),b) ∂Unified.Stable.marks a
  have eJ : J = J' := by
    funext v
    unfold J J'
    rw [inserted_atom hVal,compError_atom]
  have eR : R = R' := by
    funext v
    unfold R R'
    apply integral_congr_ae
    filter_upwards with y
    rw [inserted_levy hVal]
    simp only [J',V,integral_const_mul]
  rw [eJ,eR]
  exact stable_temporal S A hA hn T t hh hc k x hx hβ s j w b₀

/-- Gaussian counterpart, with the actual inserted twice-right derivative. -/
theorem gaussian_inserted_temporal {W₀ : WhiteNoise P FF}
    (S : Gaussian.Solution W₀ γ μ X u)
    (A : ℝ) (hA : 0 < A) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (s j w b₀ : Polynomial ℝ)
    (F : Unified.Theory08.Test) (W Q : ℝ → ℝ)
    (hVal : ∀ ρ : FiniteMeasure ℝ, F (∫ r, W r ∂(ρ : Measure ℝ))
      (Unified.Theory08.normalized W Q (ρ : Measure ℝ)) = temporalV x₀ β c h k x s j w b₀ ρ) :
    let ν := stopped P (shapeStop X u A (2*γ) n T t)
    let J := fun v : (Ω × ℝ) × ℝ =>
      rate u (2*γ) v * rightD (rightD (inserted F W Q (preState X v.1 : Measure ℝ) v.2)) 0
    let R := fun v : Ω × ℝ => ∫ y, J (v,y)
    Integrable J (ν.prod volume) ∧ Integrable R ν ∧
    R =ᵐ[ν] (fun v =>
      (∫ y, NGL.covariance X u γ x₀ β s 0 c h k x (v,y)) +
      (∫ y, NGL.covariance X u γ x₀ β j 2 c h k x (v,y)) +
      (∫ y, NGL.covariance X u γ x₀ β w 1 c h k x (v,y)) -
      (∫ y, NGL.covariance X u γ x₀ β b₀ 3 c h k x (v,y))) := by
  intro ν J R
  let V := temporalV x₀ β c h k x s j w b₀
  let J' := fun v : (Ω × ℝ) × ℝ =>
    rate u (2*γ) v * NG.rightSecond V (preState X v.1) v.2
  let R' := fun v : Ω × ℝ => ∫ y, J' (v,y)
  have eJ : J = J' := by
    funext v
    unfold J J'
    rw [inserted_second hVal]
  have eR : R = R' := by
    unfold R R'
    rw [eJ]
  rw [eJ,eR]
  exact gaussian_temporal S A hA hn T t hh hc k x hx hβ s j w b₀

#print axioms stable_inserted_temporal
#print axioms gaussian_inserted_temporal
end Unified.DotTakeover.CertificateNoise14
