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

theorem enlarge (A H : (ℝ × ℝ) → ℝ → ℝ) (a b R t : ℝ) (ha : 0 < a)
    (eq : ∀ y s, 0 < y.2 → A y s = H y s)
    (off : ∀ y s, H y s ≠ 0 → s ∈ Ioc 0 t ∧ y.1 ∈ Ioc (-R) R ∧ y.2 ∈ Ioc a b)
    (h : (∫ y, (∫ s, A y s ∂clockVol t) ∂(space R).prod (cut a b)) ≤ 0) :
    (∫ y, (∫ s, H y s) ∂(volume : Measure ℝ).prod volume) ≤ 0 := by
  let B := Ioc (-R) R ×ˢ Ioc a b
  have restr (y : ℝ × ℝ) : (∫ s in Ioc 0 t, H y s) = ∫ s, H y s := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun s h' => Classical.byContradiction fun n => h' (off y s n).1
  have out (y : ℝ × ℝ) (hy : y ∉ B) : (∫ s, H y s) = 0 := by
    have eh : H y = 0 := funext fun s => Classical.byContradiction fun n => hy (off y s n).2
    simp [eh]
  have e : (∫ y in B, (∫ s, H y s) ∂(volume : Measure ℝ).prod volume) =
      ∫ y, (∫ s, H y s) ∂(volume : Measure ℝ).prod volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero out
  rw [← e]
  unfold space cut at h
  rw [Measure.prod_restrict] at h
  refine le_of_eq_of_le ?_ h
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with y hy
  rw [←restr]
  exact integral_congr_ae (Eventually.of_forall fun s => (eq y s (ha.trans hy.2.1)).symm)
