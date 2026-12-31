import Box14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace Gen.Par.Physical

/-- Variables t,x,h. The original distribution is on t>0,h>0. -/
abbrev TXH := ℝ × ℝ × ℝ
def φ₀ (p : TXH → ℝ) : Test := fun t x h => p (t,x,h)
def φh (p : TXH → ℝ) : Test := fun t x h => deriv (fun r => p (t,x,r)) h
def φs (p : TXH → ℝ) : Test := fun t x h => deriv (fun r => p (r,x,h)) t
def φx (p : TXH → ℝ) : Test := fun t x h => deriv (fun r => p (t,r,h)) x
def φxx (p : TXH → ℝ) : Test := fun t x h => deriv (deriv (fun r => p (t,r,h))) x

def SmoothBoxGoal (p : TXH → ℝ) :=
  ∃ (a b R : ℝ) (T : ℝ≥0) (K : ℝ), 0 < a ∧ a < b ∧ 0 < R ∧ 0 < T ∧
    (∀ q ∈ tsupport p, q.1 ∈ Ioo 0 (T:ℝ) ∧ q.2.1 ∈ Ioo (-R) R ∧ q.2.2 ∈ Ioo a b) ∧
    TestBox a b R T (φ₀ p) (φh p) (φs p) (φx p) (φxx p) K ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℝ),
      Integrable (ca a σ (φ₀ p) (φh p)) (boxVol μ T R a b) ∧
      Integrable (cb a (φs p)) (boxVol μ T R a b) ∧
      Integrable (cc a (φxx p)) (boxVol μ T R a b)

/-- Deliver the theorem smooth_box : SmoothBoxStatement in a separate file importing L39Goal.
Use a separate working dir, the original run13.sh LEAN_PATH, and import Box14.
Only prove the compact smooth test input. State derivatives, gates, time slices and
stopped mean, actual paths and final drift are being handled by L18. -/
def SmoothBoxStatement :=
  ∀ p : TXH → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
  (∀ q, 0 ≤ p q) → (∀ q ∈ tsupport p, 0 < q.1 ∧ 0 < q.2.2) → SmoothBoxGoal p
#check SmoothBoxGoal
#check SmoothBoxStatement
