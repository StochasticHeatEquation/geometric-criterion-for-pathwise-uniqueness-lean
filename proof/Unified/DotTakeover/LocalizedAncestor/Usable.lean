import Unified.DotTakeover.LocalizedAncestor.Terminal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The very same scale u also has at least one visit time on the tail
of the grids. This statement is derived from the sampling inequalities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000

open Unified.Local16
open Unified.Local17.Physical (powerIndex)

def eta (u b : ℝ) := u^b
def stepSize (u b a : ℝ) := eta u b ^ (1/a)
def visits (u b a : ℝ) := ⌊Hit27.lag u / stepSize u b a⌋₊

theorem usable_near_zero {a b : ℝ} (h : 1 < b/a) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 1 ≤ visits u b a := by
  let p := (b/a - 1)/2
  have hp : 0 < p := by unfold p; linarith
  have ht : Tendsto (fun u : ℝ => u^p) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hp.ne'] using hid.rpow_const (p:=p) (.inr hp.le)
  have hl : Tendsto (fun u : ℝ => |Real.log u| * u^p) (𝓝[>] 0) (𝓝 0) := by
    have t := (tendsto_log_div_rpow_nhdsGT_zero (show -p < 0 by linarith)).abs
    rw [abs_zero] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    rw [Real.rpow_neg hu'.le,div_inv_eq_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu'.le _)]
  have hs : Tendsto (fun u : ℝ => ((1+|Real.log u|)*u^p)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_mul,one_mul,zero_add,zero_pow (by decide : 2 ≠ 0)] using (ht.add hl).pow 2
  filter_upwards [self_mem_nhdsWithin,hs.eventually (gt_mem_nhds zero_lt_one)] with u hu hsmall
  have hu' : 0 < u := hu
  have hd : 0 < stepSize u b a := by unfold stepSize eta; positivity
  have he : stepSize u b a = u * (u^p)^2 := by
    unfold stepSize eta
    rw [← Real.rpow_mul hu'.le,← Real.rpow_mul_natCast hu'.le]
    conv_rhs => lhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu']
    congr 1
    unfold p
    push_cast
    ring
  rw [visits,Nat.one_le_floor_iff,le_div_iff₀ hd,one_mul,he,Hit27.lag,
    le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right hu'.le (le_of_lt hsmall))
  ring

theorem usable_grid {D b a : ℝ} (hD : 0 < D) (h : 1 < b/a) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ half N, 1 ≤ visits (unitTime D i) b a := by
  have ha : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (unitTime D) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => div_pos (scale_pos i) hD⟩
    change Tendsto (fun i => scale i / D) atTop (𝓝 0)
    simpa only [zero_div] using ha.div_const D
  obtain ⟨I,hI⟩ := eventually_atTop.mp (hu.eventually (usable_near_zero h))
  filter_upwards [eventually_ge_atTop (2*I)] with N hn i hi
  have := (half_iff.mp hi).1
  exact hI i (by omega)

theorem cut_range {t : ℝ} (ht : t ∈ times) (i : ℕ) :
    0 < t - scale i ∧ (cut (scale i) t : ℝ) = t - scale i ∧ cut (scale i) t ≤ 2 := by
  have hs : scale i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : 0 < t - scale i := by linarith [show 5/4 ≤ t from ht.1]
  have he : (cut (scale i) t : ℝ) = t - scale i := Real.coe_toNNReal _ hp.le
  refine ⟨hp,he,NNReal.coe_le_coe.mp ?_⟩
  rw [he]
  norm_num
  linarith [show t ≤ 3/2 from ht.2,scale_pos i]

end Unified.DotTakeover.LocalizedAncestor
