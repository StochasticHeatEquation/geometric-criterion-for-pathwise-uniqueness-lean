import Unified.Theory09.SharpRule

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

variable [F.IsRightContinuous] [F.IsComplete P]

/-- At fixed lag h the physical heat generator has two second-derivative
slots. The normalized spatial density enters with the original factor z².
The last summand comes from the Gaussian mixed variation. -/
def shapeDrift (X : Paths.Process Ω) (u : Paths.Field Ω) (γ h k x c l : ℝ)
    (p : Ω × ℝ) :=
  let d := Real.sqrt (c/h)
  let w := weight h k x
  regularHeat X h k x d l p +
    (-2*l*(c/h)) * shapeDiagonal u d x w p +
    2 * ∫ y, (w y)^2 * rate u (2*γ) (p,y)

/-- Bochner integrability both on the stopped space-time measure and
after integration over the actual random time interval. -/
theorem sharp_window_rule (S : Gaussian.Solution W γ μ X u)
    (ha : 0 < a) (hm : 0 < n) (T t : ℝ≥0) (hh : a ≤ h)
    (k x : ℝ) (hc' : 0 < c) (hl : 0 ≤ l) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1)
    (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let σ := shapeStop X u a (2*γ) n T t
    let G := sharpHeat h k x c l
    let L := shapeDrift X u γ h k x c l
    let I := fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), L (ω,s)
    Integrable (finalPair X σ t G) P ∧ Integrable L (stopped P σ) ∧ Integrable I P ∧
      (∫ ω, finalPair X σ t G ω ∂P) - squarePair G μ = ∫ ω, I ω ∂P := by
  intro σ G L I
  let ν := stopped P σ
  let w := weight h k x
  let d := Real.sqrt (c/h)
  let R := regularHeat X h k x d l
  let D := shapeDiagonal u d x w
  let A := fun p : (Ω × ℝ) × ℝ => (w p.2)^2 * rate u (2*γ) p
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha (2*γ) n T t
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  have : IsFiniteMeasure ν := stopped_finite hσ ht
  obtain ⟨hY,hR,hD,hA,hE⟩ := sharp_shape_rule S ha hm T t hh k x hc' hl hc hk hn hi hs
  have hi : Integrable (fun p => ∫ y, A (p,y)) ν := hA.integral_prod_left
  have hd : Integrable (fun p => (-2*l*(c/h))*D p) ν := hD.const_mul _
  have hr : Integrable (fun p => R p + (-2*l*(c/h))*D p) ν := hR.add hd
  have hL : Integrable L ν := hr.add (hi.const_mul 2)
  obtain ⟨hI,he⟩ := stopped_fubini hσ ht hL
  refine ⟨hY,hL,hI,hE.trans (Eq.trans ?_ he.symm)⟩
  change _ = ∫ p, R p + (-2*l*(c/h))*D p + 2 * (∫ y, A (p,y)) ∂ν
  erw [integral_add hr (hi.const_mul 2),integral_add hR hd,integral_const_mul,
    integral_const_mul,integral_prod A hA]
  rw [integral_const_mul]

end Unified.Theory09
