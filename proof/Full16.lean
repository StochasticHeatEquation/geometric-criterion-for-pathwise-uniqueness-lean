import Enlarge16
import Bounds16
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
def DistributionSign (P : Gen.Par) (μ : Measure Ω) (X : Unified.Paths.Process Ω)
    (s j₀ w b₀ f : Polynomial ℝ) (σ : ℝ) (p : TXH → ℝ) : Prop :=
  (∫ y, (∫ t, expectation_form P μ X s j₀ w b₀ f σ p y t)
    ∂(volume : Measure ℝ).prod volume) ≤ 0

theorem drift_of_box (S : PowerData μ F γ ν X u) (pa : P.α = alpha S) (pj : P.j = alpha S*γ)
    (σ : ℝ) (sign : FullShape P (suiteOf s j₀ w b₀ f hj) σ)
    (p : TXH → ℝ) (ready : SmoothBoxGoal p) :
    DistributionSign P μ X s j₀ w b₀ f σ p := by
  obtain ⟨a,b,R,T,K,ha,hab,hr,ht,hs,box,bd⟩ := ready
  obtain ⟨ia,ib,ic⟩ := bd μ σ
  let B : ℝ × ℝ → ℝ → ℝ := fun y t =>
    expected P (suiteOf s j₀ w b₀ f hj) μ X a ha σ (φ₀ p) (φh p) (φs p) (φxx p) y.1 y.2 t
  have inner : (∫ y, (∫ t, B y t ∂clockVol T) ∂(space R).prod (cut a b)) ≤ 0 :=
    window_drift P ha s j₀ w b₀ f hj S pa pj hab.le hr.le box (full_sign P _ sign) ia ib ic
  refine enlarge B (expectation_form P μ X s j₀ w b₀ f σ p) a b R T ha
    (fun y t h => expectation_eq P ha s j₀ w b₀ f hj σ p y t h) ?_ inner
  intro y t n
  have e : (t,y) ∈ tsupport p := by
    by_contra off
    exact n (expectation_out P s j₀ w b₀ f σ p y t off)
  obtain ⟨gt,gx,gh⟩ := hs _ e
  exact ⟨⟨gt.1,gt.2.le⟩,⟨gx.1,gx.2.le⟩,⟨gh.1,gh.2.le⟩⟩

def TestDistribution (P : Gen.Par) (μ : Measure Ω) (X : Unified.Paths.Process Ω)
    (s j₀ w b₀ f : Polynomial ℝ) (σ : ℝ) :=
  ∀ p : TXH → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
    (∀ q, 0 ≤ p q) → (∀ q ∈ tsupport p, 0 < q.1 ∧ 0 < q.2.2) →
    DistributionSign P μ X s j₀ w b₀ f σ p

theorem certificate_drift_of_smooth_box (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ)
    (σ : ℝ) (sign : FullShape P (suiteOf s j₀ w b₀ f hj) σ)
    (tests : SmoothBoxStatement) :
    UniformValues P s j₀ w b₀ f ∧ TestDistribution P μ X s j₀ w b₀ f σ :=
  ⟨original_bounds P s j₀ w b₀ f hj,
    fun p sm cp hp ip => drift_of_box P s j₀ w b₀ f hj S pa pj σ sign p (tests p sm cp hp ip)⟩
