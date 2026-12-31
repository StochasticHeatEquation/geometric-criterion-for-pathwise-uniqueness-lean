import Actual.MarkMean
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}
variable {α : Index} {k : ℕ} (L : Limit.Layer α k)
variable {a γ : ℝ} (b : Conditional.Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)

def recipe : Scheme :=
  match b with
  | .power => ⟨univ,k,1/(k:ℝ),γ,mean L,MeasurableSet.univ,by positivity,
      by positivity,hg,mean_pos L⟩
  | .regularized ξ hξ A hi _ _ =>
      ⟨A,k,ξ,γ,mean L,hi.measurableSet,by positivity,hξ,hg,mean_pos L⟩

theorem recipe_mean : (recipe L b hk hg).c = mean L := by cases b <;> rfl

theorem recipe_coeff (y : ℝ) (r : ℝ≥0) :
    let p := recipe L b hk hg
    cutoff p.A p.n p.ξ p.γ y r = (Conditional.coefficient b γ k y r).toReal := by
  classical
  have he : y ∈ Icc (-(k:ℝ)) (k:ℝ) ↔ |y| ≤ k := abs_le.symm
  have h (ξ : ℝ) (hξ : 0 < ξ) :
      (ENNReal.ofReal ((min (r:ℝ) k + ξ)^γ - ξ^γ)).toReal =
        (min (r:ℝ) k + ξ)^γ - ξ^γ :=
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.rpow_le_rpow hξ.le
      (le_add_of_nonneg_left (by positivity)) hg.1))
  cases b with
  | power =>
    simp only [recipe,cutoff,indicator,mem_inter_iff,he,mem_univ,and_true,
      max_eq_right (NNReal.coe_nonneg _),Conditional.coefficient]
    split
    · exact (h _ (by positivity)).symm
    · rfl
  | regularized ξ hξ A _ _ _ =>
    by_cases hy : |y| ≤ k <;> by_cases hA : y ∈ A <;>
      simp only [recipe,cutoff,indicator,mem_inter_iff,he,hy,hA,
        max_eq_right (NNReal.coe_nonneg _),Conditional.coefficient] <;> simp [h ξ hξ]

theorem shot_sector {ν : Measure Point} (hν : Boxes k ν) {t : ℝ≥0} (w : Point → ℝ)
    (hw : ∀ z : Point, ¬ |z.2.1| ≤ (k:ℝ) → w z = 0) (x : ℝ) :
    Limit.shot (history k ν t : Measure Point) w t x = Limit.shot ν w t x := by
  change Limit.shot ((clean k ν).restrict (sector k t)) w _ _ = _
  rw [clean_eq hν,past_shot,past_shot, Measure.restrict_restrict (earlier_meas _),
    inter_comm (earlier (t:ℝ)),← Measure.restrict_restrict (sector_meas k t) (t:=earlier t) (μ:=ν)]
  rw [← integral_indicator (sector_meas k t)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (earlier_meas (t:ℝ))] with z hz
  by_cases h : |z.2.1| ≤ k
  · rw [indicator_of_mem (show z ∈ sector k t from ⟨hz.1,NNReal.coe_lt_coe.mp hz.2,h⟩)]
  simp [hw z h]

theorem compensator (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape) (t x : ℝ) :
    Limit.shot (Limit.select L (intensity α)) (strength p (field p μ d M)) t x =
      mean L * loss (fun s y => cutoff p.A p.n p.ξ p.γ y (field p μ d M s y)) t x := by
  have hm : Measurable (Function.uncurry (field p μ d M)) :=
    (field_meas p μ d).comp (f:=fun z => (M,z)) (measurable_const.prodMk measurable_id)
  refine shot_mean L (b:=fun s y => cutoff p.A p.n p.ξ p.γ y (field p μ d M s y)) ?_
    (fun _ _ => ((Joint.evolution p).bounds _ _).1) (B:=p.n^p.γ) ?_ t x
  · exact (measurable_cutoff p.support _ _ _).comp
      (f:=fun z : ℝ × ℝ => (z.2,field p μ d M z.1 z.2)) (measurable_snd.prodMk hm)
  · intro s y
    have he := (Joint.evolution p).bounds y (field p μ d M s y)
    change ‖(Joint.evolution p).b y (field p μ d M s y)‖ ≤ _
    rw [Real.norm_of_nonneg he.1]
    exact he.2

end SHEClosed.Actual.Driven
