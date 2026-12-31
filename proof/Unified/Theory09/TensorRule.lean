import Unified.Theory09.Square

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K L : ℝ → ℝ → ℝ} {Z : Ω → ℝ}

def heatSlot (K : ℝ → ℝ → ℝ) (ν : FiniteMeasure ℝ) :=
  (1/2:ℝ) * squarePair (slot K) ν

theorem heatSlot_add (h : SmoothSum K) (k : SmoothSum L) (ν : FiniteMeasure ℝ) :
    heatSlot (fun x y => K x y + L x y) ν = heatSlot K ν + heatSlot L ν := by
  rw [heatSlot,slot_add h k,square_add h.slot_smooth k.slot_smooth,mul_add]
  rfl

theorem heatSlot_pure (f g : ℝ → ℝ) (ν : FiniteMeasure ℝ) :
    heatSlot (fun x y => f x * g y) ν = driftPair f g ν := by
  rw [heatSlot,slot_pure,square_pure,driftPair,mul_assoc]

/-- The second slot is the first slot of the transposed kernel under ν ⊗ ν. -/
def tensorRule (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (u : Paths.Field Ω) (γ : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  let ν := stopped P σ
  let Y := fun ω => squarePair K (X (endTime σ t ω) ω)
  let D := fun p => heatSlot K (preState X p)
  let E := fun p => heatSlot (fun y z => K z y) (preState X p)
  let R := fun p => K p.2 p.2 * rate u (2*γ) p
  Integrable Y P ∧ Integrable D ν ∧ Integrable E ν ∧ Integrable R (ν.prod volume) ∧
    (∫ ω, Y ω ∂P) - squarePair K μ =
      (∫ p, D p ∂ν) + (∫ p, E p ∂ν) + 2 * ∫ p, R p ∂ν.prod volume

omit [IsProbabilityMeasure P] in
theorem tensorRule.add {t : ℝ≥0} (h : SmoothSum K) (k : SmoothSum L)
    (hi : tensorRule P μ X σ t u γ K) (hj : tensorRule P μ X σ t u γ L) :
    tensorRule P μ X σ t u γ (fun y z => K y z + L y z) := by
  obtain ⟨a₁,b₁,c₁,d₁,e₁⟩ := hi
  obtain ⟨a₂,b₂,c₂,d₂,e₂⟩ := hj
  simp only [tensorRule,square_add h k,heatSlot_add h k,heatSlot_add h.swap k.swap,add_mul]
  refine ⟨a₁.add a₂,b₁.add b₂,c₁.add c₂,d₁.add d₂,?_⟩
  rw [integral_add a₁ a₂,integral_add b₁ b₂,integral_add c₁ c₂,integral_add d₁ d₂]
  linarith

variable [F.IsRightContinuous] [F.IsComplete P]

theorem gaussian_tensor (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hz : Contraction μ X (shapeStop X u a (2*γ) n T t) t K Z) :
    tensorRule P μ X (shapeStop X u a (2*γ) n T t) t u γ K := by
  induction hz with
  | @pure f g hf hg =>
    have he : (fun y z => f z * g y) = (fun y z => g y * f z) :=
      funext fun y => funext fun z => mul_comm _ _
    simp only [tensorRule,he,square_pure,heatSlot_pure]
    exact gaussian_product S ha n T t hf hg
  | add h k i j => exact tensorRule.add h.smooth k.smooth i j

theorem gaussian_heat_tensor (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (h k x : ℝ) (hK : SmoothSum K) :
    tensorRule P μ X (shapeStop X u a (2*γ) n T t) t u γ
      (fun y z => weight h k x y * weight h k x z * K y z) := by
  obtain ⟨_,hz⟩ := hK.contract μ X (shapeStop X u a (2*γ) n T t) t h k x
  exact gaussian_tensor S ha n T t hz

end Unified.Theory09
