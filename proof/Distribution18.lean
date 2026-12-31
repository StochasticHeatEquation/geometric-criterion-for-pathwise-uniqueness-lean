import Complete16
import Bridge18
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
/- R16 evaluates the temporal sign only where z > 0. There v is in (0,1].
   This specialization reuses window_drift, smooth_tests and enlarge without
   equating a totalized quotient at zero to the continuous extension. -/
theorem drift_of_positive_shape (S : PowerData μ F γ ν X u) (pa : P.α = alpha S) (pj : P.j = alpha S*γ)
    (σ : ℝ) (sign : P.ShapeSign (suiteOf s j₀ w b₀ f hj) σ)
    (p : TXH → ℝ) (ready : SmoothBoxGoal p) :
    DistributionSign P μ X s j₀ w b₀ f σ p := by
  obtain ⟨a,b,R,T,K,ha,hab,hr,ht,hs,box,bd⟩ := ready
  obtain ⟨ia,ib,ic⟩ := bd μ σ
  let B : ℝ × ℝ → ℝ → ℝ := fun y t =>
    expected P (suiteOf s j₀ w b₀ f hj) μ X a ha σ (φ₀ p) (φh p) (φs p) (φxx p) y.1 y.2 t
  have inner : (∫ y, (∫ t, B y t ∂clockVol T) ∂(space R).prod (cut a b)) ≤ 0 :=
    window_drift P ha s j₀ w b₀ f hj S pa pj hab.le hr.le box sign ia ib ic
  refine enlarge B (expectation_form P μ X s j₀ w b₀ f σ p) a b R T ha
    (fun y t h => expectation_eq P ha s j₀ w b₀ f hj σ p y t h) ?_ inner
  intro y t n
  have e : (t,y) ∈ tsupport p := by
    by_contra off
    exact n (expectation_out P s j₀ w b₀ f σ p y t off)
  obtain ⟨gt,gx,gh⟩ := hs _ e
  exact ⟨⟨gt.1,gt.2.le⟩,⟨gx.1,gx.2.le⟩,⟨gh.1,gh.2.le⟩⟩


theorem certificate_drift_positive (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ) (σ : ℝ)
    (sign : P.ShapeSign (suiteOf s j₀ w b₀ f hj) σ) :
    UniformValues P s j₀ w b₀ f ∧ TestDistribution P μ X s j₀ w b₀ f σ :=
  ⟨original_bounds P s j₀ w b₀ f hj,
    fun p sm cp hp ip => drift_of_positive_shape P s j₀ w b₀ f hj S pa pj σ sign p
      (smooth_tests p sm cp hp ip)⟩

theorem certificate_drift_extended (S : PowerData μ F γ ν X u)
    (pa : P.α = alpha S) (pj : P.j = alpha S*γ) (σ : ℝ)
    (q : Fin 8 → ℝ → ℝ)
    (hq : L29Shape.Quotients (AA).S (AA).B (AA).J (AA).W q)
    (sign : ∀ n, Gen.Par.regular n → ∀ v ∈ Icc (0:ℝ) 1,
      L18Finite.extended P AA (stats (ac n) (P.mu n) n) q σ v ≤ 0) :
    UniformValues P s j₀ w b₀ f ∧ TestDistribution P μ X s j₀ w b₀ f σ := by
  apply certificate_drift_positive P s j₀ w b₀ f hj S pa pj σ
  intro n hn v hv
  rw [← L18Finite.extended_pos P AA _ q σ hv.1 hq]
  exact sign n hn v ⟨hv.1.le,hv.2⟩

#print axioms drift_of_positive_shape
#print axioms certificate_drift_positive
#print axioms certificate_drift_extended
end Gen.Par.Physical
