import Unified.DotTakeover.NGL.Cusp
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

def value (B : ℝ → ℝ) (i : Fin 4) (c h k x : ℝ) (ρ : FiniteMeasure ℝ) :=
  shapeTests B originalG originalK (law c h k x ρ) i

theorem value_eq (hh : 0 < h) (k x c : ℝ) (B : ℝ → ℝ) (i : Fin 4) :
    value B i c h k x = NG.shapeValue B i c h k x (sharp c h x) :=
  funext fun ρ => law_value hh k x c B original_good (fun _ _ => rfl) (sharp_good c h x) ρ i

omit m in
theorem second_eq (X : Paths.Process Ω) (x₀ β : ℝ) (p : Polynomial ℝ)
    (c h k x : ℝ) (i : Fin 4) (v : (Ω × ℝ) × ℝ) :
    NG.rightSecond (value (Bsharp x₀ β p) i c h k x) (preState X v.1) v.2 =
      actualSecond X x₀ β p c h k x i v := rfl

def physicalHeat (X : Paths.Process Ω) (u : Paths.Field Ω) (B : ℝ → ℝ)
    (i : Fin 4) (c h k x : ℝ) (v : Ω × ℝ) :=
  let ρ := preState X v
  let ν := law c h k x ρ
  heatChain B (deriv B) (mass ν) (lin ν originalG) (quad ν originalK)
    (dz (weight h k x) ρ) (dz (NG.profile c h k x) ρ) (sharpVariation X u c h k x v) i

theorem heat_ae (S : Gaussian.Solution W γ μ X u) (σ : Ω → WithTop ℝ≥0)
    (hh : 0 < h) (c k x : ℝ) (B : ℝ → ℝ) (i : Fin 4) :
    physicalHeat X u B i c h k x =ᵐ[stopped P σ] fun v =>
      baseHeat B i c h k x (sharp c h x) (preState X v) + flag i * sharpSlot X u B c h k x v := by
  filter_upwards [stopped_left S.paths σ] with v hv
  simp only [physicalHeat,law_mass hh,law_lin hh,
    law_quad hh k x c original_good (fun _ _ => rfl) (sharp_good c h x),sharpSlot,coeff]
  rw [hv]
  exact heat_split B _ _ _ _ _ _ i

def covariance (X : Paths.Process Ω) (u : Paths.Field Ω) (γ x₀ β : ℝ) (p : Polynomial ℝ)
    (i : Fin 4) (c h k x : ℝ) (v : (Ω × ℝ) × ℝ) :=
  rate u (2*γ) v * actualSecond X x₀ β p c h k x i v

theorem gaussian_physical (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u a (2*γ) n T t
    let ν := stopped P σ
    let B := Bsharp x₀ β p
    let V := value B i c h k x
    let Y := fun ω => V (X (endTime σ t ω) ω)
    let H := physicalHeat X u B i c h k x
    let J := covariance X u γ x₀ β p i c h k x
    Integrable Y P ∧ Integrable H ν ∧ Integrable J (ν.prod volume) ∧
      (∫ ω, Y ω ∂P) - V μ = (∫ v, H v ∂ν) + ∫ v, J v ∂ν.prod volume := by
  intro σ ν B V Y H J
  obtain ⟨hs,hy,hd,hq,he⟩ := sharp_result S ha hn T t hh hc k x hx hβ p i
  have hv := value_eq (ha.trans_le hh) k x c B i
  rw [← hv] at hy hq he
  have hh' := heat_ae S σ (ha.trans_le hh) c k x B i
  have hq' : (fun v : (Ω × ℝ) × ℝ => NG.rightSecond V (preState X v.1) v.2 * rate u (2*γ) v)
      =ᵐ[ν.prod volume] J := by
    filter_upwards with v
    exact mul_comm _ _
  refine ⟨hy,(hd.add (hs.const_mul (flag i))).congr hh'.symm,hq.congr hq',he.trans ?_⟩
  rw [integral_congr_ae hh',integral_add hd (hs.const_mul (flag i)),integral_const_mul,
    integral_congr_ae hq']

#print axioms gaussian_physical
end Unified.NGL
