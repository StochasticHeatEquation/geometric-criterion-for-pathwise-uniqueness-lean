import Form16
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

open Unified.DotTakeover.ShapeTransform
def FullShape (P : Gen.Par) (A : Suite) (σ : ℝ) :=
  ∀ n : ℝ → ℝ, Measurable n → (∀ t, 0 ≤ n t) → IsProbabilityMeasure (ac n) →
    Integrable (fun t => n t^2) → Integrable (fun t => t^2*n t) →
    ∀ v ∈ Icc (0:ℝ) 1, P.shape A (stats (ac n) (P.mu n) n) σ v ≤ 0

theorem full_sign {σ : ℝ} (h : FullShape P A σ) : P.ShapeSign A σ := by
  rintro n ⟨m,p,g,b,k⟩ v hv
  exact h n m p g b k v ⟨hv.1.le,hv.2⟩

def UniformValues (P : Gen.Par) (s j₀ w b₀ f : Polynomial ℝ) :=
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h > 0, ∀ x, ∀ m : FiniteMeasure ℝ,
      |certificatePsi P.x₀ P.β P.c h P.k x s j₀ w m| ≤ C ∧
      |Unified.NGL.value (Bsharp P.x₀ P.β b₀) 3 P.c h P.k x m| ≤ C ∧
      |certificateSpace P.x₀ P.β P.c h P.k x f m| ≤ C ∧
      |certificateTemporal P.x₀ P.β P.c h P.k x s j₀ w b₀ m| ≤ C

include hj in
theorem original_bounds : UniformValues P s j₀ w b₀ f := by
  obtain ⟨C,hC,h⟩ := P.bounded AA
  refine ⟨C,hC,fun a ha x m => ?_⟩
  let q := P.stateAt m a x ha
  obtain ⟨p,t,k,_⟩ := h _ q.nz _ q.prob
  have e := P.certificate_values m ha x s j₀ w b₀ f hj
  have hp : P.psi AA q.z q.n = certificatePsi P.x₀ P.β P.c a P.k x s j₀ w m := e.1
  have ht : P.test AA q.z q.n = certificateTemporal P.x₀ P.β P.c a P.k x s j₀ w b₀ m := e.2.1
  have hf : P.H (AA).F q.z = certificateSpace P.x₀ P.β P.c a P.k x f m := e.2.2
  rw [← hp,← hf,← ht]
  exact ⟨p,by
    rw [show Unified.NGL.value (Bsharp P.x₀ P.β b₀) 3 P.c a P.k x m =
        P.psi AA q.z q.n - P.test AA q.z q.n by
      rw [hp,ht,certificateTemporal];ring]
    simpa only [test,sub_sub_cancel] using (h _ q.nz _ q.prob).2.2.2,k,t⟩
