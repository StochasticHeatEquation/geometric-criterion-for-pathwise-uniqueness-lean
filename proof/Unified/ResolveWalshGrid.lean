import Unified.ResolveWalshSlab

/-! Include a slab only if the full prefix variance remains within budget.
This decision is measurable at the left endpoint. Doubling the exponent
parameter then bounds the second moment uniformly over all grids. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian.WalshExp
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) {n : ℕ} (G : ElementaryGrid n)
    (a : G.Data P F)

def spent (i : Fin n) (ω : Ω) := ∑ j ∈ Finset.Iic i, cost (a j) (G.right j) ω
def factor (L l : ℝ) (i : Fin n) (ω : Ω) := if spent G a i ω ≤ L then l else 0
def term (L l : ℝ) (i : Fin n) (ω : Ω) :=
  factor G a L l i ω * (a i).integral W (G.right i) ω -
    (factor G a L l i ω)^2 * cost (a i) (G.right i) ω / 2

def logGrid (L l : ℝ) (ω : Ω) := ∑ i, term W G a L l i ω
def budget (ω : Ω) := ∑ i, cost (a i) (G.right i) ω

omit [IsProbabilityMeasure P] in
lemma factor_meas (L l : ℝ) (i : Fin n) : Measurable[F (G.left i)] (factor G a L l i) := by
  have hm : Measurable[F (G.left i)] (spent G a i) := by
    let : MeasurableSpace Ω := F (G.left i)
    refine Finset.measurable_fun_sum _ fun j hj => ?_
    rcases (Finset.mem_Iic.mp hj).eq_or_lt with rfl|h
    · exact cost_meas (m:=m) _ _
    exact (cost_meas (m:=m) (a j) _).mono (F.mono ((G.ordered j).trans (G.separated j i h))) le_rfl
  exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const

lemma term_meas (L l : ℝ) (i : Fin n) :
    Measurable[F (G.right i)] (term W G a L l i) := by
  have hi : Measurable[F (G.right i)] ((a i).integral W (G.right i)) := by
    let : MeasurableSpace Ω := F (G.right i)
    refine Finset.measurable_fun_sum _ fun j _ =>
      (((a i).measurable j).mono (F.mono (G.ordered i)) le_rfl).mul
        (W.past _ _ fun p hp => hp.1.2)
  have hl := (factor_meas G a L l i).mono (F.mono (G.ordered i)) le_rfl
  exact (hl.mul hi).sub (((hl.pow_const 2).mul
    ((cost_meas (a i) _).mono (F.mono (G.ordered i)) le_rfl)).div_const 2)

lemma logGrid_meas (L l : ℝ) : Measurable (logGrid W G a L l) :=
  Finset.measurable_fun_sum _ fun i _ => (term_meas W G a L l i).mono (F.le _) le_rfl

theorem grid_exp (L l : ℝ) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    (∫⁻ ω in A, posExp (logGrid W G a L l ω) ∂P) = P A := by
  rw [← lintegral_indicator (F.le _ _ hA)]
  suffices ∀ I : Finset (Fin n), (∫⁻ ω, A.indicator
      (fun ω => posExp (∑ i ∈ I, term W G a L l i ω)) ω ∂P) = P A from this _
  intro I
  induction I using Finset.induction_on_max with
  | empty => simp [posExp,lintegral_indicator (F.le _ _ hA)]
  | insert i S hS ih =>
    have hn : i ∉ S := fun hi => lt_irrefl i (hS i hi)
    let Z := A.indicator (fun ω => posExp (∑ j ∈ S, term W G a L l j ω))
    have hz : Measurable[F (G.left i)] Z := by
      have hm : Measurable[F (G.left i)] (fun ω => ∑ j ∈ S, term W G a L l j ω) := by
        let : MeasurableSpace Ω := F (G.left i)
        exact Finset.measurable_fun_sum _ fun j hj =>
          (term_meas (m:=m) W G a L l j).mono (F.mono (G.separated j i (hS j hj))) le_rfl
      exact (Real.measurable_exp.comp hm).ennreal_ofReal.indicator (F.mono zero_le _ hA)
    refine Eq.trans ?_ ((slab W (a i) (G.right i) hz (factor_meas G a L l i)).trans ih)
    apply lintegral_congr
    intro ω
    by_cases hw : ω ∈ A
    · simp only [indicator_of_mem hw,Z,Finset.sum_insert hn,
        posExp_add,term]
      exact mul_comm _ _
    simp [hw,Z]

include W in
theorem logGrid_eq (L l : ℝ) (ω : Ω) (hb : budget G a ω ≤ L) :
    logGrid W G a L l ω = l * G.integral a W ω - l^2 * budget G a ω / 2 := by
  have he (i) : factor G a L l i ω = l := by
    unfold factor
    refine ite_eq_left (le_trans ?_ hb)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      cost_nonneg W (a j) _ _
  simp only [logGrid,term,he,Finset.sum_sub_distrib,← Finset.sum_div,
    ← Finset.mul_sum,ElementaryGrid.integral,budget]

theorem grid_second {L : ℝ} (hL : 0 ≤ L) (l : ℝ) :
    (∫⁻ ω, ‖Real.exp (logGrid W G a L l ω)‖ₑ ^ 2 ∂P) ≤ posExp (l^2 * L) := by
  have hm : (∫⁻ ω, posExp (logGrid W G a L (2*l) ω) ∂P) = 1 := by
    simpa using grid_exp W G a L (2*l) (A:=univ) MeasurableSet.univ
  refine le_trans (b:=∫⁻ ω, posExp (l^2*L) * posExp (logGrid W G a L (2*l) ω) ∂P)
    (lintegral_mono ?_) ?_
  · intro ω
    let S := Finset.univ.filter (fun i => spent G a i ω ≤ L)
    have hs : (∑ i ∈ S, cost (a i) (G.right i) ω) ≤ L := by
      rcases S.eq_empty_or_nonempty with h|h
      · rwa [h,Finset.sum_empty]
      have hmax := (Finset.mem_filter.mp (S.max'_mem h)).2
      refine le_trans ?_ hmax
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_Iic.mpr (S.le_max' i hi)) (fun j _ _ => cost_nonneg W (a j) _ _)
    have he : 2 * logGrid W G a L l ω =
        l^2 * (∑ i ∈ S, cost (a i) (G.right i) ω) + logGrid W G a L (2*l) ω := by
      unfold logGrid S
      rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold term factor
      split_ifs <;> ring
    dsimp only
    rw [Real.eNorm_of_nonneg (Real.exp_pos _).le,← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_natCast_mul,Nat.cast_ofNat,he,← posExp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg l)) le_rfl))
  rw [lintegral_const_mul' _ _ (show posExp (l^2*L) ≠ ∞ from ENNReal.ofReal_ne_top),hm,mul_one]

end Unified.Gaussian.WalshExp
#print axioms Unified.Gaussian.WalshExp.grid_exp
#print axioms Unified.Gaussian.WalshExp.grid_second
