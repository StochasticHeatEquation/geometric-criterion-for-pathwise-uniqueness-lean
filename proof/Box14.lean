import End14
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

variable {φ dh ds dx dxx : Test} {K σ : ℝ}
theorem box_drift [IsSFiniteKernel D.m]
    (hab : a ≤ b) (hr : 0 ≤ R) (test : TestBox a b R D.T φ dh ds dx dxx K)
    (sign : P.ShapeSign AA σ)
    (ver : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o)
    (good : ∀ᵐ z ∂ST μ D.T, RegularNow D (field u) z)
    (mean : ∀ i, TSlice P μ D a ha AA u R b i)
    (n : Ω → ℝ → Measure ℝ) (laws : ∀ᵐ o ∂μ, pathLaw P D (a:=a) n o)
    (ia : Integrable (ca a σ φ dh) dV) (ib : Integrable (cb a ds) dV)
    (ic : Integrable (cc a dxx) dV) :
    (∫ p, P.adjoint AA σ (atH a p) (lift φ p) (lift dh p) (lift ds p) (lift dxx p)
      ((win P D ha).now p) ∂dV) ≤ 0 := by
  let W := win P D ha
  refine P.removeStops AA dV W.now W.stopped W.active (ca a σ φ dh) (cb a ds)
    (cc a dxx) ia ib ic ?_ ?_ ?_
  · exact (ending P ha (R:=R) (b:=b) laws).mono (fun p hp => W.alternative p hp)
  · intro i
    obtain ⟨h,t,x⟩ := left_integrable P D ha AA μ R b i σ φ dh ds dxx ia ib ic
    exact ((h.add t).add x).aestronglyMeasurable
  · exact fun i => stopped_negative P ha s j₀ w b₀ f hj hab hr test sign ver good i (mean i) ia ib ic
