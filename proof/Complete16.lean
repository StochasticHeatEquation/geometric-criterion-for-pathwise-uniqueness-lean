import Coeffs16
import Faces16
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

open scoped ContDiff
variable {p : TXH → ℝ} {S₀ R₀ B₀ : ℝ}

theorem smooth_tests : SmoothBoxStatement := by
  intro p sm cp pos ip
  obtain ⟨a,b,R,T,ha,hb,hr,ht,hb'⟩ := frame p cp ip
  obtain ⟨K,hk⟩ := test_faces sm cp pos hb'
  refine ⟨a,b,R,T,K,ha,hb,hr,ht,hb',hk,?_⟩
  intro Ω _ μ _ σ
  exact coeff_integrals sm ha b R T σ

/-- Actual weak Gaussian or stable power solution, including zero initial
measure. All polynomial suites satisfying the sole algebraic constraint on
J are covered. The degree-seventeen specialization is given separately. -/
theorem certificate_drift (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ) (σ : ℝ)
    (sign : FullShape P (suiteOf s j₀ w b₀ f hj) σ) :
    UniformValues P s j₀ w b₀ f ∧ TestDistribution P μ X s j₀ w b₀ f σ :=
  certificate_drift_of_smooth_box P s j₀ w b₀ f hj S pa pj σ sign smooth_tests

theorem certificate_drift_original (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ) (σ : ℝ)
    (_ds : s.natDegree ≤ 17) (_db : b₀.natDegree ≤ 17) (_df : f.natDegree ≤ 17)
    (_dj : j₀.natDegree ≤ 17) (_dw : w.natDegree ≤ 17)
    (sign : ∀ n : ℝ → ℝ, Measurable n → (∀ t, 0 ≤ n t) → IsProbabilityMeasure (ac n) →
      Integrable (fun t => n t^2) → Integrable (fun t => t^2*n t) →
      ∀ v ∈ Icc (0:ℝ) 1, P.shape (suiteOf s j₀ w b₀ f hj) (stats (ac n) (P.mu n) n) σ v ≤ 0) :
    UniformValues P s j₀ w b₀ f ∧
    ∀ p : TXH → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∀ q, 0 ≤ p q) → (∀ q ∈ tsupport p, 0 < q.1 ∧ 0 < q.2.2) →
      (∫ y, (∫ t, expectation_form P μ X s j₀ w b₀ f σ p y t)
        ∂(volume : Measure ℝ).prod volume) ≤ 0 :=
  certificate_drift P s j₀ w b₀ f hj S pa pj σ sign

#check certificate_drift_original
#print axioms certificate_drift_original
