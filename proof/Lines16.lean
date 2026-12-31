import Full16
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
theorem line_smooth (p : TXH → ℝ) (hp : ContDiff ℝ ∞ p)
    (L : TXH → ℝ → TXH) (r : TXH → ℝ) (v : TXH)
    (hL : ∀ q, HasDerivAt (L q) v (r q)) (he : ∀ q, L q (r q) = q) :
    ContDiff ℝ ∞ (fun q => deriv (fun s => p (L q s)) (r q)) := by
  have h : (fun q => deriv (fun s => p (L q s)) (r q)) =
      fun q => fderiv ℝ p q v := by
    funext q
    have e := (((hp.differentiable (by simp)) (L q (r q))).hasFDerivAt.comp_hasDerivAt
      (r q) (hL q)).deriv
    rw [he q] at e
    exact e
  rw [h]
  exact (hp.fderiv_right (by simp)).clm_apply contDiff_const

theorem hsmooth (p : TXH → ℝ) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (fun q : TXH => φh p q.1 q.2.1 q.2.2) :=
  line_smooth p hp (fun q s => (q.1,q.2.1,s)) (fun q => q.2.2) (0,0,1)
    (fun q => (hasDerivAt_const _ _).prodMk
       ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))) (fun _ => rfl)
theorem tsmooth (p : TXH → ℝ) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (fun q : TXH => φs p q.1 q.2.1 q.2.2) :=
  line_smooth p hp (fun q s => (s,q.2)) (fun q => q.1) (1,0,0)
    (fun q => (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)) (fun _ => rfl)
theorem xsmooth (p : TXH → ℝ) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (fun q : TXH => φx p q.1 q.2.1 q.2.2) :=
  line_smooth p hp (fun q s => (q.1,s,q.2.2)) (fun q => q.2.1) (0,1,0)
    (fun q => (hasDerivAt_const _ _).prodMk
       ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))) (fun _ => rfl)
theorem xxsmooth (p : TXH → ℝ) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (fun q : TXH => φxx p q.1 q.2.1 q.2.2) :=
  xsmooth _ (xsmooth p hp)
