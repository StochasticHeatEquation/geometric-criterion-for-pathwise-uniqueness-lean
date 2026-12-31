import Unified.DotTakeover.NGL.Window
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

theorem value_zero (hh : 0 < h) (c : ℝ) (B : ℝ → ℝ) (i : Fin 4)
    (hz : Z h k x ρ = 0) : value B i c h k x ρ = 0 := by
  unfold value
  rw [shapeTests_zero B originalG originalK ((law_mass hh c k x ρ).trans hz)]

/-- Only the limiting diagonal equals one. No condition on the diagonal of
the finite tensor sums or the positive-scale smoothing is required. -/
theorem smooth_diagonal (c h y : ℝ) {φ : ℝ → ℝ} (hf : Continuous φ)
    (hk : HasCompactSupport φ) (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1) :
    Tendsto (fun η => smooth c h φ η y y) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have ht := smooth_limit hf hk hn hi (by norm_num : (0:ℝ) ≤ 119/100)
    (Real.sqrt (c/h)*(y-y))
  simpa only [smooth,plane,sub_self,mul_zero,abs_zero,Real.exp_zero] using ht

def densityHeat (X : Paths.Process Ω) (u : Paths.Field Ω) (B : ℝ → ℝ)
    (i : Fin 4) (c h k x : ℝ) (v : Ω × ℝ) :=
  let w := weight h k x
  heatChain B (deriv B) (weightedMass u w v) (leftL u w c h x v) (leftQ u w c h x v)
    ((1/2:ℝ) * weightedMass u (deriv (deriv w)) v)
    ((1/2:ℝ) * weightedMass u (deriv (deriv (NG.profile c h k x))) v)
    (sharpVariation X u c h k x v) i

theorem physicalHeat_density (S : Gaussian.Solution W γ μ X u) (σ : Ω → WithTop ℝ≥0)
    (hh : 0 < h) (c k x : ℝ) (B : ℝ → ℝ) (i : Fin 4) :
    physicalHeat X u B i c h k x =ᵐ[stopped P σ] densityHeat X u B i c h k x := by
  filter_upwards [actual_left_pairings S.paths σ c h k x hh,stopped_left S.paths σ] with v hP hv
  obtain ⟨hm,hL,hQ⟩ := hP
  unfold physicalHeat law densityHeat
  dsimp only
  rw [hm,hL originalG originalG_meas,hQ originalK originalK_meas,
    hv (deriv (deriv (weight h k x))),hv (deriv (deriv (NG.profile c h k x)))]
  rfl

theorem generator_density (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (c k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u a (2*γ) n T t
    let B := Bsharp x₀ β p
    generator X u γ x₀ β p i c h k x =ᵐ[stopped P σ] fun v =>
      densityHeat X u B i c h k x v +
      ∫ y, rate u (2*γ) (v,y) * densitySecond u x₀ β p c h k x i (v,y) := by
  intro σ B
  have hz := (shape_coefficients S.paths ha hh (2*γ) k x hn T t).1
  have hq := actualSecond_ae_density S.paths σ hx hβ p c h k x (ha.trans_le hh) hz i
  filter_upwards [physicalHeat_density S σ (ha.trans_le hh) c k x B i,Measure.ae_ae_of_ae_prod hq]
    with v hv hq'
  apply congrArg₂ (· + ·) hv
  apply integral_congr_ae
  filter_upwards [hq'] with y hy
  exact congrArg (rate u (2*γ) (v,y) * ·) hy

#print axioms generator_density
end Unified.NGL
