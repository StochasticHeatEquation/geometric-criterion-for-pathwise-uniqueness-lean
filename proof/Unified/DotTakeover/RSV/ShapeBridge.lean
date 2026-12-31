import Unified.DotTakeover.RSV.Physical
import Unified.DotTakeover.ShapePhysical
import Unified.DotTakeover.ShapeTransform

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform (Bsharp Bsharp_regular)
open Polynomial

def rowTest (B : ℝ → ℝ) : Fin 4 → Test :=
  ![Theory08.mass B, single B, pair B, primitive B]

/-- The Theory08 and stopped-shape normalizations agree as measures. -/
theorem same_state (c h k x : ℝ) (hh : 0 < h) (m : Measure ℝ) :
    normalized (Theory09.weight h k x) (shapeCoordinate c h x) m =
      normLaw (weightedLaw c h k x m) := by
  rw [normalized, normLaw, weightedLaw_mass c h k x hh m, one_div]
  rfl

theorem same_tests (c h k x : ℝ) (hh : 0 < h) (m : Measure ℝ) (B : ℝ → ℝ)
    (hz : 0 < ∫ y, Theory09.weight h k x y ∂m) :
    shapeTests B originalG originalK (weightedLaw c h k x m) = fun i =>
      rowTest B i (∫ y, Theory09.weight h k x y ∂m)
        (normalized (Theory09.weight h k x) (shapeCoordinate c h x) m) := by
  rw [shapeTests, weightedLaw_mass c h k x hh m, ite_eq_right hz.ne', same_state c h k x hh m]
  funext i
  fin_cases i <;> rfl

def physicalCurve (c h k x : ℝ) (m : Measure ℝ) (B : ℝ → ℝ) (i : Fin 4) (y w : ℝ) :=
  shapeTests B originalG originalK (weightedLaw c h k x (m + atom w y)) i

theorem same_insertion (c h k x : ℝ) (hh : 0 < h) (m : Measure ℝ) (B : ℝ → ℝ)
    (hz : 0 < ∫ y, Theory09.weight h k x y ∂m) (i : Fin 4) (y : ℝ) :
    EqOn (physicalCurve c h k x m B i y)
      (inserted (rowTest B i) (Theory09.weight h k x) (shapeCoordinate c h x) m y) (Ici 0) := by
  intro w hw
  have hm : 0 < ∫ s, Theory09.weight h k x s ∂(m + atom w y) := by
    rw [atom, new_mass hz hw y]
    have hp := Theory09.weight_nonneg hh k x y
    exact mul_pos hz (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (div_nonneg hp hz.le) hw))
  exact congrFun (same_tests c h k x hh (m + atom w y) B hm) i

theorem Bsharp_bounds {x β : ℝ} (hx : x ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x)/(1-x))) (P : ℝ[X]) :
    ContDiffOn ℝ 2 (Bsharp x β P) (Ioi 0) ∧ LogBounds (Bsharp x β P) := by
  obtain ⟨h,_,_,M,hM,hb⟩ := Bsharp_regular hx hβ P
  refine ⟨h, 2*M, fun z hz => ?_⟩
  obtain ⟨h0,h1,h2⟩ := hb z hz
  unfold delta2 delta
  exact ⟨by linarith, by linarith, (abs_add_le _ _).trans (by linarith)⟩

theorem heat_rate_finite (α : ℝ) (hα : 1 < α) (c h k x z : ℝ) (hh : 0 < h)
    (hz : 0 < z) (π : Measure ℝ) [IsFiniteMeasure π] :
    IsFiniteMeasure (relativeRate α z (Theory09.weight h k x) (shapeCoordinate c h x) π) := by
  apply relativeRate_finite
  obtain ⟨_,M,_,_,hw⟩ := Theory09.weight_window hh (le_refl h) |x| k
  have ha := Theory09.weight_measurable hh k x
  apply Integrable.of_bound (by fun_prop) ((M/z)^α)
  filter_upwards with y
  have hp := div_nonneg (Theory09.weight_nonneg hh k x y) hz.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp _)]
  exact Real.rpow_le_rpow hp (div_le_div_of_nonneg_right
    (hw h ⟨le_rfl,le_rfl⟩ x le_rfl y).2 hz.le) (by linarith)

/-- The four exact stopped-shape tests, including the primitive, at arbitrary
finite physical rate π. No new stochastic process is introduced. -/
theorem shape_row (α : ℝ) (hα : 1 < α) (h₂ : α ≤ 2)
    (c h k x : ℝ) (hh : 0 < h) (m π : Measure ℝ) [IsFiniteMeasure π]
    (hz : 0 < ∫ y, Theory09.weight h k x y ∂m)
    (B : ℝ → ℝ) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) (i : Fin 4) :
    let a := Theory09.weight h k x
    let L := shapeCoordinate c h x
    let z := ∫ y, a y ∂m
    let n := normLaw (weightedLaw c h k x m)
    let μ := relativeRate α z a L π
    let v := physicalCurve c h k x m B i
    (∀ y, Domain α (v y)) ∧ Integrable (fun y => A α (v y)) π ∧
      (∫ y, A α (v y) ∂π) = z * N α μ (rowTest B i) z n := by
  intro a L z n μ v
  have ha (y : ℝ) : 0 < a y :=
    mul_pos (Real.rpow_pos_of_pos hh _) (SheTheorem.heatKernel_pos hh _)
  have ha0 (y : ℝ) := (ha y).le
  have hL : Measurable L := coordinate_measurable c h x
  have hn : normalized a L m = n := same_state c h k x hh m
  let : IsProbabilityMeasure n := hn ▸ normalized_probability ha0 hL hz
  let : IsFiniteMeasure μ := heat_rate_finite α hα c h k x z hh hz π
  obtain ⟨h0,h1,h2,h3⟩ := paper_rows α hα h₂ z hz n μ B hb hl
  have row : Computes α μ (rowTest B i) z n (N α μ (rowTest B i) z n) := by
    fin_cases i
    · exact ⟨h0.domain,h0.outer,rfl⟩
    · exact ⟨h1.domain,h1.outer,rfl⟩
    · exact ⟨h2.domain,h2.outer,rfl⟩
    · exact ⟨h3.domain,h3.outer,rfl⟩
  have row' : Computes α μ (rowTest B i) z (normalized a L m) (N α μ (rowTest B i) z n) := by
    rw [hn]
    exact row
  obtain ⟨_,hi,he⟩ := physical_row (π := π) hα h₂ ha (Theory09.weight_measurable hh k x)
    hL hz row'
  have hg (y : ℝ) := inserted_eq (rowTest B i) ha0 hL hz y
  have hd (y : ℝ) := physical_mark hα h₂ z (div_pos (ha y) hz) (hg y) (row'.domain (L y))
  have hv (y : ℝ) := physical_mark hα h₂ z (div_pos (ha y) hz)
    ((same_insertion c h k x hh m B hz i y).trans (hg y)) (row'.domain (L y))
  have heq : (fun y => A α (v y)) = fun y => A α (inserted (rowTest B i) a L m y) :=
    funext fun y => (hv y).2.trans (hd y).2.symm
  refine ⟨fun y => (hv y).1, ?_, ?_⟩
  · rw [heq]
    exact hi
  · rw [heq]
    exact he

end Unified.DotTakeover.RSV
