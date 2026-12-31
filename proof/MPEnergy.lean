import MPPast
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace AnyRank.MP
open Unified Unified.Conv Unified.Theory10 Unified.Group16Stop
open Delayed
set_option maxHeartbeats 600000

open SheTheorem Unified.Couple.Lip
open OrderChain.Rank (H)
open scoped AnyRank.Stability

lemma energy (h : H) : ‖h‖ ^ 2 = ∫ y, ‖‖h y‖ ^ 2‖ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_pow,abs_abs]

lemma spaceTime_mem {g : ℝ → H} {μ : Measure ℝ} (hg : MemLp g 2 μ)
    {v : ℝ × ℝ → ℝ} (mv : Measurable v) (h : ∀ᵐ r ∂μ, ⇑(g r) =ᵐ[volume] fun y => v (r,y)) :
    MemLp v 2 (μ.prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm mv.aestronglyMeasurable).mpr
  apply (integrable_prod_iff ((mv.norm.pow_const 2).aestronglyMeasurable)).mpr
  constructor
  · filter_upwards [h] with r hr
    exact (memLp_two_iff_integrable_sq_norm (Lp.memLp (g r)).aestronglyMeasurable).mp
      (Lp.memLp (g r)) |>.congr (hr.mono fun _ he => by simp only [he])
  apply ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).congr
  filter_upwards [h] with r hr
  rw [energy]
  exact integral_congr_ae (hr.mono fun _ he => by simp only [he])
#print axioms spaceTime_mem
