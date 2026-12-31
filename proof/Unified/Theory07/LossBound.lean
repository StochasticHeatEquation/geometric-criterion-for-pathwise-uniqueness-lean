import Unified.Theory07.StageEvent

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {X : Ω → ℝ} {J i : ℕ} {q K u C : ℝ} {π₀ : Measure ℝ}

def initCost (J : ℕ) (K q C : ℝ) : ℝ := 16*C/K^4 * s J ^ (2 - 4/q)
def stageCost (K q : ℝ) (i : ℕ) : ℝ := 4*exp (-(K^2)*s i ^ (2/q-1)/16)
def lossBound (J : ℕ) (K q C : ℝ) := initCost J K q C +
  ∑ i ∈ Finset.Icc 1 J, stageCost K q i

theorem half_fourth (K q : ℝ) (i : ℕ) :
    (radius K q i / 2)^4 = K^4 * s i ^ (4/q) / 16 := by
  unfold radius
  rw [div_pow,mul_pow,← rpow_mul_natCast (s_pos i).le]
  norm_num
  ring_nf
  simp

theorem initCost_eq (hK : 0 < K) (J : ℕ) (q C : ℝ) :
    initCost J K q C = C*s J ^ 2 / (radius K q J / 2)^4 := by
  unfold initCost
  rw [rpow_sub (s_pos J),rpow_two,half_fourth]
  have hs := rpow_pos_of_pos (s_pos J) (4/q)
  field_simp

theorem initial_bound (hx : HasLaw X π₀ P) (hi : Integrable (fun x => x^4) π₀)
    (hm : (∫ x, x^4 ∂π₀) ≤ C*s J ^ 2) (hK : 0 < K) (q : ℝ) :
    P.real (initialBad X J K q) ≤ initCost J K q C := by
  let b := radius K q J / 2
  have hb : 0 < b := half_pos (radius_pos hK q J)
  have hh : initialBad X J K q ⊆ {ω | b^4 ≤ X ω ^ 4} := by
    intro ω hw
    have hl : b ≤ |X ω| := le_of_lt hw
    simpa [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ hb.le hl 4
  rw [initCost_eq hK]
  refine (measureReal_mono hh).trans ((le_div_iff₀ (pow_pos hb 4)).mpr ?_)
  rw [mul_comm]
  have hu := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => show 0 ≤ X ω ^ 4 by positivity) (hx.integrable_comp hi) (b^4)
  exact hu.trans ((hx.integral_comp hi.aestronglyMeasurable).le.trans hm)

theorem stageCost_eq (K q : ℝ) (i : ℕ) :
    stageCost K q i = 4*exp (-((radius K q i / 2)^2)/(2*(horizon i : ℝ))) := by
  unfold stageCost radius
  rw [rpow_sub (s_pos i),rpow_one,div_pow,mul_pow,← rpow_mul_natCast (s_pos i).le]
  change _ = 4*exp (-(K^2 * s i ^ (1/q * (↑(2 : ℕ) : ℝ)) / 2^2) / (2*(2*s i)))
  rw [show 1/q * (↑(2 : ℕ) : ℝ) = 2/q by push_cast; ring]
  congr 2
  ring

theorem stage_bound (h : IsBrownianReal W P) (hK : 0 < K) (q : ℝ) (i : ℕ) :
    P.real (hits (absW W) (Iic (horizon i)) (radius K q i / 2)) ≤ stageCost K q i := by
  rw [stageCost_eq]
  exact abs_max h (show (0 : ℝ) < 2*s i by exact mul_pos (by norm_num) (s_pos i))
    (half_pos (radius_pos hK q i))

theorem stage_sup_bound (h : IsBrownianReal W P) (hK : 0 < K) (q : ℝ) (i : ℕ) :
    P.real (supEvent W (horizon i) (radius K q i / 2)) ≤ stageCost K q i := by
  rw [measureReal_def,measure_congr (supEvent_ae h _ _)]
  exact stage_bound h hK q i

theorem loss_bound (h : IsBrownianReal W P) (hx : HasLaw X π₀ P)
    (hi : Integrable (fun x => x^4) π₀)
    (hm : (∫ x, x^4 ∂π₀) ≤ C*s J ^ 2) (hK : 0 < K) (hq : 2 < q) (u : ℝ) :
    P.real (failure X W J u K q) ≤ lossBound J K q C := by
  refine ((measureReal_mono (μ := P) (failure_subset X W J u hK hq)
    (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans ?_
  refine add_le_add (initial_bound hx hi hm hK q) ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => stage_bound h hK q i

#print axioms half_fourth
#print axioms initCost_eq
#print axioms initial_bound
#print axioms stageCost_eq
#print axioms stage_bound
#print axioms stage_sup_bound
#print axioms loss_bound
end Unified.Theory07.Killing
