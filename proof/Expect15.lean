import Solution15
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


def expected (P : Gen.Par) (A : Suite) (μ : Measure Ω) (X : Unified.Paths.Process Ω)
    (a : ℝ) (ha : 0 < a) (σ : ℝ) (φ dh ds dxx : Test) (x h t : ℝ) : ℝ :=
  let q := fun o => P.stateAt (X t.toNNReal o) (posH a h) x (posH_pos ha h)
  (φ t x h + posH a h * dh t x h + σ * φ t x h) *
    (∫ o, P.psi A (q o).z (q o).n ∂μ) +
  (-posH a h * ds t x h) * (∫ o, P.test A (q o).z (q o).n ∂μ) +
  (-posH a h / 2 * dxx t x h) * (∫ o, P.H A.F (q o).z ∂μ)

variable {φ dh ds dx dxx : Test} {K σ : ℝ}

theorem expect_mean [IsSFiniteKernel D.m]
    (ver : ∀ᵐ o ∂μ, Matches D X o) (σ : ℝ) (φ dh ds dxx : Test) (x h t : ℝ) :
    (∫ o, P.adjoint A σ (posH a h) (φ t x h) (dh t x h) (ds t x h) (dxx t x h)
      ((win P D ha).now ((t,o),x,h)) ∂μ) =
      expected P A μ X a ha σ φ dh ds dxx x h t := by
  let q := fun o => (win P D ha).now ((t,o),x,h)
  let r := fun o => P.stateAt (X t.toNNReal o) (posH a h) x (posH_pos ha h)
  have hqr : q =ᵐ[μ] r := by
    filter_upwards [ver] with o ho
    change P.stateAt (D.m (t,o)) (posH a h) x (posH_pos ha h) = r o
    rw [ho t]
  have rd : Readable q := (P.path_readable D (fun o => o) (fun _ => t)
    (fun _ => posH a h) (fun _ => x) (fun _ => posH_pos ha h)
    measurable_id measurable_const measurable_const measurable_const).1
  obtain ⟨mp,mt,mf⟩ := P.tests_meas A q rd
  obtain ⟨B,_,bnd⟩ := P.bounded A
  have bd (o : Ω) := bnd _ (q o).nz _ (q o).prob
  have ip : Integrable (fun o => P.psi A (r o).z (r o).n) μ := by
    refine ((integrable_const B).mono' mp.aestronglyMeasurable ?_).congr ?_
    · exact Eventually.of_forall fun o => by rw [Real.norm_eq_abs];exact (bd o).1
    · exact hqr.mono fun o he => by dsimp only;rw [he]
  have it : Integrable (fun o => P.test A (r o).z (r o).n) μ := by
    refine ((integrable_const B).mono' mt.aestronglyMeasurable ?_).congr ?_
    · exact Eventually.of_forall fun o => by rw [Real.norm_eq_abs];exact (bd o).2.1
    · exact hqr.mono fun o he => by dsimp only;rw [he]
  have ih : Integrable (fun o => P.H A.F (r o).z) μ := by
    refine ((integrable_const B).mono' mf.aestronglyMeasurable ?_).congr ?_
    · exact Eventually.of_forall fun o => by rw [Real.norm_eq_abs];exact (bd o).2.2.1
    · exact hqr.mono fun o he => by dsimp only;rw [he]
  let u₁ := φ t x h + posH a h * dh t x h + σ * φ t x h
  let u₂ := -posH a h * ds t x h
  let u₃ := -posH a h / 2 * dxx t x h
  have mix : Integrable (fun o =>
      u₁ * P.psi A (r o).z (r o).n + u₂ * P.test A (r o).z (r o).n) μ :=
    (ip.const_mul u₁).add (it.const_mul u₂)
  calc
    _ = ∫ o, u₁ * P.psi A (r o).z (r o).n + u₂ * P.test A (r o).z (r o).n +
        u₃ * P.H A.F (r o).z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hqr] with o e
      rw [← e]
      rfl
    _ = _ := by
      rw [integral_add mix (ih.const_mul u₃),
        integral_add (ip.const_mul u₁) (it.const_mul u₂)]
      simp only [integral_const_mul]
      rfl
