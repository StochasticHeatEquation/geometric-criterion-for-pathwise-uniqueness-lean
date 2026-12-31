import Unified.Laplace30.AtomicProduct

/-! Two clipped alternating grids for arbitrary starts. Points outside
the growing compact interval are sent to zero before rounding. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


def trimStart (n : ℕ) (x : ℝ) := (Icc (-(n:ℝ)) n).indicator id x

def raster (n : ℕ) (a : ℝ) : ℝ → ℝ := rounding n a ∘ trimStart n

def nodes (n : ℕ) (a : ℝ) := rounding n a '' Icc (-(n:ℝ)) n

theorem nodes_finite (n : ℕ) (a : ℝ) : (nodes n a).Finite :=
  rounding_finite n a isCompact_Icc

theorem raster_meas (n : ℕ) (a : ℝ) : Measurable (raster n a) :=
  (rounding_meas ..).comp (measurable_id.indicator measurableSet_Icc)

theorem raster_nodes (n : ℕ) (a : ℝ) (μ : State) :
    (μ.map (raster n a)) (nodes n a)ᶜ = 0 := by
  rw [FiniteMeasure.map_apply μ (raster_meas ..) (nodes_finite ..).measurableSet.compl]
  have h : raster n a ⁻¹' (nodes n a)ᶜ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    apply hx
    refine ⟨trimStart n x,?_,rfl⟩
    by_cases h : x ∈ Icc (-(n:ℝ)) n
    · simpa [trimStart,indicator_of_mem h] using h
    · rw [trimStart,indicator_of_notMem h]
      exact ⟨by simp,by simp⟩
  simp [h]

theorem raster_mass (n : ℕ) (a : ℝ) (μ : State) :
    mass (μ.map (raster n a)) = mass μ := by
  rw [mass,Measure.real,FiniteMeasure.toMeasure_map,Measure.map_apply (raster_meas ..)
    MeasurableSet.univ,preimage_univ]
  rfl

theorem raster_limit {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) :
    Tendsto (fun n => raster n a x) atTop (𝓝 x) := by
  refine (rounding_tendsto ha x).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  have hi : x ∈ Icc (-(n:ℝ)) n := abs_le.mp hn
  simp only [raster,Function.comp_apply,trimStart,indicator_of_mem hi,id_eq]

theorem weak_raster {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (μ : State) :
    Tendsto (fun n => μ.map (raster n a)) atTop (𝓝 μ) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have h := tendsto_integral_of_dominated_convergence (μ := μ.toMeasure)
    (F := fun n x => g (raster n a x)) (f := g) (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (raster_meas n a)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _)
    (ae_of_all _ fun x => (g.continuous.tendsto x).comp (raster_limit ha x))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [FiniteMeasure.toMeasure_map,integral_map (raster_meas n a).aemeasurable
    g.continuous.measurable.aestronglyMeasurable]

end Unified.Laplace30
