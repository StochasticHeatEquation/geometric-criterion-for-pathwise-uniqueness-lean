import Unified.Theory07.LossBound
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {X : Ω → ℝ} {J i : ℕ} {q K u C : ℝ} {π₀ : Measure ℝ}

def ratio (q : ℝ) : ℝ := (1/2 : ℝ) ^ (1-2/q)
def majorant (K q C : ℝ) := 16*C/K^4 + 64/K^2 * (1 - ratio q)⁻¹

theorem ratio_pos (q : ℝ) : 0 < ratio q := rpow_pos_of_pos (by norm_num) _

theorem ratio_lt (hq : 2 < q) : ratio q < 1 := by
  have hq' : 0 < q := by linarith
  exact rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr ((div_lt_one hq').mpr hq))

theorem ratio_pow (q : ℝ) (i : ℕ) : s i ^ (1-2/q) = ratio q ^ i := by
  unfold s ratio
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm,
    rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]

theorem stage_geometric (hK : 0 < K) (q : ℝ) (i : ℕ) :
    stageCost K q i ≤ 64/K^2 * ratio q ^ i := by
  let x := K^2 * s i ^ (2/q-1) / 16
  have hx : 0 < x := div_pos (mul_pos (pow_pos hK _) (rpow_pos_of_pos (s_pos i) _))
    (by norm_num)
  have he : x ≤ exp x := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  have hh : exp (-x) ≤ x⁻¹ := by rw [exp_neg]; exact inv_anti₀ hx he
  unfold stageCost
  rw [neg_mul,neg_div]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  unfold x
  rw [← ratio_pow,show 2/q-1 = -(1-2/q) by ring,rpow_neg (s_pos i).le]
  have hs := rpow_pos_of_pos (s_pos i) (1-2/q)
  field_simp
  ring

theorem series_summable (hK : 0 < K) (hq : 2 < q) : Summable (stageCost K q) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (by norm_num) (exp_pos _).le)
    (stage_geometric hK q)
    ((summable_geometric_of_lt_one (ratio_pos q).le (ratio_lt hq)).mul_left (64/K^2))

theorem stages_bound (hK : 0 < K) (hq : 2 < q) (J : ℕ) :
    ∑ i ∈ Finset.Icc 1 J, stageCost K q i ≤ 64/K^2 * (1 - ratio q)⁻¹ := by
  refine (Finset.sum_le_sum (s := Finset.Icc 1 J) (fun i _ => stage_geometric hK q i)).trans ?_
  rw [← Finset.mul_sum,← tsum_geometric_of_lt_one (ratio_pos q).le (ratio_lt hq)]
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one (ratio_pos q).le (ratio_lt hq)).sum_le_tsum _
      (fun _ _ => (pow_pos (ratio_pos q) _).le)) (by positivity)

theorem init_uniform (hC : 0 ≤ C) (hq : 2 < q) (J : ℕ) (K : ℝ) :
    initCost J K q C ≤ 16*C/K^4 := by
  have hs : s J ≤ 1 := by simpa [s] using s_anti (Nat.zero_le J)
  have hp : 0 ≤ 2 - 4/q := sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < q)).mpr (by linarith))
  exact mul_le_of_le_one_right (by positivity) (rpow_le_one (s_pos J).le hs hp)

theorem loss_uniform (hK : 0 < K) (hq : 2 < q) (hC : 0 ≤ C) (J : ℕ) :
    lossBound J K q C ≤ majorant K q C :=
  add_le_add (init_uniform hC hq J K) (stages_bound hK hq J)

theorem majorant_limit (q C : ℝ) : Tendsto (fun K => majorant K q C) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := 16*C)).div_atTop
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0) (α := ℝ))
  have h₂ := (tendsto_const_nhds (x := (64 : ℝ))).div_atTop
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0) (α := ℝ))
  simpa only [majorant,zero_mul,add_zero] using h₁.add (h₂.mul_const (1 - ratio q)⁻¹)

theorem loss_nonneg (hC : 0 ≤ C) (J : ℕ) (K q : ℝ) :
    0 ≤ lossBound J K q C := by
  unfold lossBound initCost
  have hs := s_pos J
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (exp_pos _).le)

theorem loss_limit (hq : 2 < q) (hC : 0 ≤ C) :
    TendstoUniformly (fun K J => lossBound J K q C) (fun _ => 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),(majorant_limit q C).eventually
    (gt_mem_nhds hε)] with K hK hεK
  intro J
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (loss_nonneg hC J K q)]
  exact (loss_uniform hK hq hC J).trans_lt hεK

theorem uniform_threshold (hq : 2 < q) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ J, lossBound J K q C < ε := by
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.1 ((majorant_limit q C).eventually (gt_mem_nhds hε))
  refine ⟨max 1 K₀,le_max_left _ _,?_⟩
  intro K hK J
  obtain ⟨hl,hr⟩ := max_le_iff.mp hK
  exact (loss_uniform (by linarith : 0 < K) hq hC J).trans_lt (hK₀ K hr)

#print axioms ratio_pos
#print axioms ratio_lt
#print axioms ratio_pow
#print axioms stage_geometric
#print axioms series_summable
#print axioms stages_bound
#print axioms init_uniform
#print axioms loss_uniform
#print axioms majorant_limit
#print axioms loss_nonneg
#print axioms loss_limit
#print axioms uniform_threshold
end Unified.Theory07.Killing
