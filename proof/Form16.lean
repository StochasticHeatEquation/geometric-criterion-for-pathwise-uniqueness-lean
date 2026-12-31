import Real15
import L39Goal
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
def expectation_form (P : Gen.Par) (μ : Measure Ω) (X : Unified.Paths.Process Ω)
    (s j₀ w b₀ f : Polynomial ℝ) (σ : ℝ) (p : TXH → ℝ) (y : ℝ × ℝ) (t : ℝ) :=
  let x := y.1
  let h := y.2
  let m := X t.toNNReal
  (φ₀ p t x h + h * φh p t x h + σ * φ₀ p t x h) *
    (∫ o, certificatePsi P.x₀ P.β P.c h P.k x s j₀ w (m o) ∂μ) +
  (-h * φs p t x h) *
    (∫ o, certificateTemporal P.x₀ P.β P.c h P.k x s j₀ w b₀ (m o) ∂μ) +
  (-h / 2 * φxx p t x h) *
    (∫ o, certificateSpace P.x₀ P.β P.c h P.k x f (m o) ∂μ)

theorem expectation_out (σ : ℝ) (p : TXH → ℝ) (y : ℝ × ℝ) (t : ℝ)
    (e : (t,y) ∉ tsupport p) :
    expectation_form P μ X s j₀ w b₀ f σ p y t = 0 := by
  have hx := notMem_tsupport_iff_eventuallyEq.mp e
  have ds : (fun z => p (z,y)) =ᶠ[𝓝 t] 0 := hx.comp_tendsto
    ((show Continuous (fun z : ℝ => (z,y)) by fun_prop).tendsto t)
  have dh : (fun z => p (t,y.1,z)) =ᶠ[𝓝 y.2] 0 := hx.comp_tendsto
    ((show Continuous (fun z : ℝ => (t,y.1,z)) by fun_prop).tendsto y.2)
  have dx : (fun z => p (t,z,y.2)) =ᶠ[𝓝 y.1] 0 := hx.comp_tendsto
    ((show Continuous (fun z : ℝ => (t,z,y.2)) by fun_prop).tendsto y.1)
  have h0 : p (t,y) = 0 := hx.eq_of_nhds
  have ht : φs p t y.1 y.2 = 0 := by
    change deriv (fun z => p (z,y)) t = 0
    rw [ds.deriv_eq];simp
  have hr : φh p t y.1 y.2 = 0 := by
    rw [φh,dh.deriv_eq];simp
  have hs : φxx p t y.1 y.2 = 0 := by
    rw [φxx,dx.deriv.deriv_eq];simp
  have hp : φ₀ p t y.1 y.2 = 0 := h0
  simp [expectation_form,ht,hr,hs,hp]

theorem expectation_eq (σ : ℝ) (p : TXH → ℝ) (y : ℝ × ℝ) (t : ℝ)
    (hh : 0 < y.2) :
    expected P AA μ X a ha σ (φ₀ p) (φh p) (φs p) (φxx p) y.1 y.2 t =
      expectation_form P μ X s j₀ w b₀ f σ p y t := by
  have eq : posH a y.2 = y.2 := if_pos hh
  let q := fun o => P.stateAt (X t.toNNReal o) (posH a y.2) y.1 (posH_pos ha y.2)
  have e (o : Ω) := P.certificate_values (X t.toNNReal o) (posH_pos ha y.2) y.1 s j₀ w b₀ f hj
  have ep : (fun o => P.psi AA (q o).z (q o).n) =
      fun o => certificatePsi P.x₀ P.β P.c (posH a y.2) P.k y.1 s j₀ w (X t.toNNReal o) :=
    funext fun o => (e o).1
  have et : (fun o => P.test AA (q o).z (q o).n) =
      fun o => certificateTemporal P.x₀ P.β P.c (posH a y.2) P.k y.1 s j₀ w b₀ (X t.toNNReal o) :=
    funext fun o => (e o).2.1
  have eh : (fun o => P.H (AA).F (q o).z) =
      fun o => certificateSpace P.x₀ P.β P.c (posH a y.2) P.k y.1 f (X t.toNNReal o) :=
    funext fun o => (e o).2.2
  unfold expected
  dsimp only
  rw [ep,et,eh,eq]
  rfl
