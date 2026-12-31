import Unified.Laplace30.AtomicRaster

/-! A nonzero relative error is permitted. Only arbitrarily fine
alternating grids, with no uniform rate of convergence in the grid,
are required for the positive-time pair. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}

variable {M δ : ℝ}

def GridLoss (P : Terminal) (L M δ : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Test f L → Continuous f → HasCompactSupport f →
    ∃ᶠ n in atTop, ∀ μ ν : State, μ (nodes n 0)ᶜ = 0 → ν (nodes n (1/2))ᶜ = 0 →
      0 < mass ν → mass ν < M →
      value P f μ * (value P f ν - δ) ≤ value P f (μ+ν)

theorem AtomicProduct.grid (hp : AtomicProduct P L M) (hd : 0 ≤ δ) :
    GridLoss P L M δ := by
  intro f hf cf kf
  refine (Eventually.of_forall ?_).frequently
  intro n μ ν hm hn hz hM
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hd) (value_nn P f μ)).trans
    (hp f hf cf kf n _ _ (nodes_finite ..) (nodes_finite ..)
      (rounding_disjoint n _) (image_subset_range ..) (image_subset_range ..) μ ν hm hn hz hM)

theorem GridLoss.compact (hp : GridLoss P L M δ)
    (hs : SchemeTerminal.{u} r γ T P) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ht : 0 < T) (hf : Test f L) (cf : Continuous f) (kf : HasCompactSupport f)
    (μ ν : State) (hz : 0 < mass ν) (hm : mass ν < M) :
    value P f μ * (value P f ν - δ) ≤ value P f (μ+ν) := by
  have hc := hs.continuous_value ha hg ht hf cf
  have um := weak_raster (a := 0) (by simp) μ
  have vn := weak_raster (a := 1/2) (by norm_num) ν
  have left := ((hc.tendsto μ).comp um).mul (((hc.tendsto ν).comp vn).sub_const δ)
  have right := (hc.tendsto (μ+ν)).comp (um.add vn)
  by_contra! bad
  have neg := (right.sub left).eventually (gt_mem_nhds (sub_neg.mpr bad))
  obtain ⟨n,hn,hbad⟩ := ((hp f hf cf kf).and_eventually neg).exists
  have hl := hn _ _ (raster_nodes n 0 μ) (raster_nodes n (1/2) ν)
    (by rw [raster_mass];exact hz) (by rw [raster_mass];exact hm)
  exact (not_lt.mpr (sub_nonneg.mpr hl)) hbad

theorem GridLoss.borel (hp : GridLoss P L M δ)
    (hs : SchemeTerminal.{u} r γ T P) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hT : 0 < T) (hf : Test f L) (μ ν : State) (hz : 0 < mass ν) (hm : mass ν < M) :
    value P f μ * (value P f ν - δ) ≤ value P f (μ+ν) := by
  obtain ⟨g,test,h⟩ := hf.spatial_approx
  have tg := fun n => (test n).1
  have ht := (hs.mean hT).null_transfer h
  have hlim (μ : State) : Tendsto (fun n => value P (g n) μ) atTop (𝓝 (value P f μ)) := by
    let _ := hs.prob μ
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((tg n).payoff_int _).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with η
      rw [payoff,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (tg n).payoff_le _
    · filter_upwards [ht μ] with η hη
      have ha : Tendsto (fun n => obs (g n) η) atTop (𝓝 (obs f η)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => L)
          (fun n => (tg n).measurable.aestronglyMeasurable) (integrable_const _) ?_ hη
        intro n
        filter_upwards with y
        rw [Real.norm_of_nonneg ((tg n).nonneg _)]
        exact (tg n).bound _
      exact (Real.continuous_exp.tendsto _).comp ha.neg
  exact le_of_tendsto_of_tendsto' ((hlim μ).mul ((hlim ν).sub_const δ)) (hlim _) (fun n =>
    hp.compact hs ha hg hT (tg n) (test n).2.1 (test n).2.2 μ ν hz hm)

end Unified.Laplace30
