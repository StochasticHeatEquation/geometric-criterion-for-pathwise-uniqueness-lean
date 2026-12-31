import Actual.Recipe
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Limit.Layer α k)
variable {a γ : ℝ} (μ : FiniteMeasure ℝ) (b : Conditional.Scheme a) (hk : 0 < k)
    (hg : γ ∈ Icc (0:ℝ) 1)

def stage := generated D L (recipe L b hk hg) μ (1/(k:ℝ))

theorem stage_pred [F.IsComplete P] :
    Paths.PredictableField F.predictable (stage D L μ b hk hg) :=
  generated_pred D L _ _ _

theorem matching_shot {ω : Ω} (hν : Boxes k (observed D L ω)) {T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (ν : Measure Point) (x : ℝ) :
    let p := recipe L b hk hg
    let M := history k (observed D L ω) T
    Limit.shot ν (marked b γ k (stage D L μ b hk hg) ω) T x =
      Limit.shot ν (strength p (field p μ (1/(k:ℝ)) M)) T x := by
  intro p M
  rw [past_shot,past_shot]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (earlier_meas _)] with z hz
  have he : (stage D L μ b hk hg z.1 ω z.2.1 : ℝ) = field p μ (1/(k:ℝ)) M z.1 z.2.1 :=
    generated_at D L p μ (by positivity) hν hs hz.1 (NNReal.coe_lt_coe.mp hz.2).le _
  unfold marked strength
  rw [← he]
  have hr := recipe_coeff L b hk hg z.2.1 (stage D L μ b hk hg z.1 ω z.2.1)
  exact congrArg (fun a => heatKernel _ _ * (a * max z.2.2 0)) hr.symm

theorem pointwise_stage {ω : Ω} (hν : Boxes k (observed D L ω)) {T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (hT : 0 < T) (x : ℝ) :
    let v := stage D L μ b hk hg
    (v T ω x : ℝ) = HeatStart.evolve μ (T+1/(k:ℝ)) x +
      Limit.shot (observed D L ω) (marked b γ k v ω) T x -
      Limit.shot (Limit.select L (intensity α)) (marked b γ k v ω) T x := by
  intro v
  let p := recipe L b hk hg
  let M := history k (observed D L ω) T
  have he : (v T ω x : ℝ) = field p μ (1/(k:ℝ)) M T x :=
    generated_at D L p μ (by positivity) hν hs hT le_rfl x
  have hw (z : Point) (h : ¬ |z.2.1| ≤ (k:ℝ)) : marked b γ k v ω z = 0 := by
    simp [marked,Conditional.coefficient,h]
  rw [he,← shot_sector hν _ hw,matching_shot D L μ b hk hg hν hs,
    matching_shot D L μ b hk hg hν hs,compensator,← recipe_mean L b hk hg]
  exact (finite_solution p μ (by positivity) hs (NNReal.coe_pos.mpr hT) x).2

theorem stage_mild :
    Limit.StageMild P μ k (observed D L) (Limit.select L (intensity α)) b γ
      (stage D L μ b hk hg) := by
  filter_upwards [(Limit.boxes D L).1,sparse_history D L] with ω hν hs
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  filter_upwards with x
  have ht' := mem_Ioi.mp ht
  simpa only [Real.coe_toNNReal _ ht'.le] using
    pointwise_stage D L μ b hk hg (ω:=ω) hν (hs t.toNNReal) (Real.toNNReal_pos.mpr ht') x

theorem stage_weak [F.IsComplete P] :
    Limit.StageEq P μ k (observed D L) (Limit.select L (intensity α)) b γ
      (stage D L μ b hk hg) :=
  Limit.stage_eq hk hg.1 hg.2 (stage_pred D L μ b hk hg)
    (Limit.boxes D L).1 (Limit.boxes D L).2 (stage_mild D L μ b hk hg)

end SHEClosed.Actual.Driven
