import Unified.Local16.TestQuarter

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

variable {η γ δ K N : ℝ} {n : ℕ}

def lower (a : Index) (δ N γ K l : ℝ) (S : Set ℝ) :=
  1 / (4 * Real.exp (δ * rateCap a δ N γ K l S))

theorem lower_pos (a : Index) (δ N γ K l : ℝ) (S : Set ℝ) :
    0 < lower a δ N γ K l S := by unfold lower; positivity

theorem lower_le_one (a : Index) (hδ : 0 < δ) (hl : 0 < l) (N γ K : ℝ) (S : Set ℝ) :
    lower a δ N γ K l S ≤ 1 := by
  have hi := smallMoment_pos a hl
  have hr : 0 ≤ rateCap a δ N γ K l S :=
    mul_nonneg measureReal_nonneg (div_nonneg (sq_nonneg _) hi.le)
  unfold lower
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [Real.one_le_exp_iff.mpr (mul_nonneg hδ.le hr)]

theorem zero_success (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℝ → ℝ) (f : Fin n → ℝ → ℝ) (hη : 0 < η) (hm : 0 ≤ m₀)
    (hz : ∀ᵐ ω ∂P, X T ω = 0) :
    P.real (success A 0 X f d m₀ η T) = 1 := by
  have he : success A 0 X f d m₀ η T =ᵐ[P] (univ : Set Ω) := by
    filter_upwards [hz] with ω hω
    have hp : 0 ≤ massThreshold A m₀ := by unfold massThreshold; positivity
    simp [success,hω,pair,FiniteMeasure.toMeasure_zero,hη,hp]
  rw [measureReal_def,measure_congr he,measure_univ,ENNReal.toReal_one]

theorem joint_bounds [F.IsRightContinuous]
    (sol : LocalSolution D c.γ μ X u) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ)
    (hm : pair μ (heatKernel d) ≤ m₀) {f : Fin n → ℝ → ℝ}
    (h : ∀ i, Profile c d b L (f i)) (hη : 0 < η)
    (hl : AdmissibleCut a c.δ c.N c.γ c.K l) {C e : ℝ}
    (hb : testBudget n C e q c.δ c.N ≤ η/4)
    (hi : ∀ {I Z Q}, JumpTilt c D μ X u l I Z Q → ∀ i,
      Integrable (c.terminalErr μ X (f i) T) (Q T) ∧
      (∫ ω, |c.terminalErr μ X (f i) T ω| ∂Q T) ≤
        C * (c.δ + c.δ^e + c.N^(1-q) * c.δ^(-q/2))) :
    ∃ I Z Q, JumpTilt c D μ X u l I Z Q ∧
      (Q T).real {ω | massThreshold c.A m₀ < pair (X T ω) (heatKernel (d/2))} ≤ 1/4 ∧
      (Q T).real (c.testsFail μ X f η T) ≤ 1/4 ∧
      1/2 ≤ (Q T).real (success c.A μ X f d m₀ η T) ∧
      lower a c.δ c.N c.γ c.K l c.S ≤ P.real (success c.A μ X f d m₀ η T) := by
  obtain ⟨I,Z,Q,j⟩ := change_at c sol hl
  have : IsProbabilityMeasure (Q T) := j.probability T
  have ht := tests_quarter hη (hi j) hb
  have hs := j.success_half sol hd hT hδ hm ht
  have hh := j.transfer T _ (success_meas sol.paths.adapted μ h (by linarith) m₀ η T) hs
  rw [hδ] at hh
  exact ⟨I,Z,Q,j,j.mass_fail sol hd hT hδ hm,ht,hs,hh⟩

theorem short_transfer [F.IsRightContinuous]
    (sol : LocalSolution D c.γ μ X u) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ)
    (hm : pair μ (heatKernel d) ≤ m₀) {f : Fin n → ℝ → ℝ}
    (h : ∀ i, Profile c d b L (f i)) (hη : 0 < η)
    (hl : AdmissibleCut a c.δ c.N c.γ c.K l) {C e : ℝ}
    (hb : testBudget n C e q c.δ c.N ≤ η/4)
    (hi : ∀ {I Z Q}, JumpTilt c D μ X u l I Z Q → ∀ i,
      Integrable (c.terminalErr μ X (f i) T) (Q T) ∧
      (∫ ω, |c.terminalErr μ X (f i) T ω| ∂Q T) ≤
        C * (c.δ + c.δ^e + c.N^(1-q) * c.δ^(-q/2))) :
    lower a c.δ c.N c.γ c.K l c.S ≤ P.real (success c.A μ X f d m₀ η T) := by
  obtain ⟨_,_,_,_,_,_,_,hP⟩ := joint_bounds sol hd hT hδ hm h hη hl hb hi
  exact hP

end Unified.Local16.Control
