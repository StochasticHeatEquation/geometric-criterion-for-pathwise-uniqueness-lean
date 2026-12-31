import Unified.TailStableRisk
import Unified.TailSign

/-! Sign averaging for finite systems driven by the same compensated measure. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
noncomputable section
namespace Unified.Stable
open Unified.Tail
variable {ι : Type*} [Fintype ι]

theorem sum_abs_proj_le (x : ι → ℝ) :
    ∑ ε, |proj ε x| ≤ (Fintype.card (ι → Bool) : ℝ) * Real.sqrt (∑ i, (x i)^2) := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι → Bool ↦ (1:ℝ))
    (fun ε ↦ |proj ε x|)
  simp only [one_mul,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,sum_proj_sq] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact he.trans_eq (by ring)

theorem sum_cost_proj (x : ι → ℝ) {ℓ : ℝ} (hl : 0 < ℓ) :
    ∑ ε, cost (proj ε x / ℓ) ≤ (Fintype.card (ι → Bool) : ℝ≥0∞) *
      cost (Real.sqrt (∑ i, (x i)^2) / ℓ) := by
  unfold cost
  rw [mul_min_of_nonneg _ _ zero_le]
  simp only [Real.eNorm_eq_ofReal_abs,abs_div,abs_of_pos hl,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply le_min
  · refine (Finset.sum_le_sum fun ε _ ↦ min_le_left ..).trans ?_
    simp_rw [← ENNReal.ofReal_pow (div_nonneg (abs_nonneg _) hl.le)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ Real.sqrt (∑ i, (x i)^2) / ℓ)]
    simp_rw [div_pow,sq_abs]
    rw [← Finset.sum_div,sum_proj_sq,Real.sq_sqrt (by positivity),mul_div_assoc,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  · refine (Finset.sum_le_sum fun ε _ ↦ min_le_right ..).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (abs_nonneg _) hl.le),
      ← Finset.sum_div,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (sum_abs_proj_le x) hl.le)

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
    [F.IsComplete P] [F.IsRightContinuous]
    {g : ι → Ω × Point → ℝ} {I : ι → ℝ≥0 → Ω → ℝ}

theorem Compensated.zero (D : MarkedPRM a P F) : Compensated D 0 0 := by
  have h : MarkedPredictable F (0 : Ω × Point → ℝ) := measurable_const
  have ho : LocalOne a P (0 : Ω × Point → ℝ) := by
    intro t
    simp
  have hi := (D.canonical_iff _ _).mp (D.converges_one h ho)
  have he : D.value 0 = 0 := by ext t ω; simp [MarkedPRM.value,raw]
  rw [he] at hi
  exact hi.compensated h ho.localCost

theorem compensated_proj (hi : ∀ i, Compensated D (g i) (I i)) (ε : ι → Bool) :
    Compensated D (fun z ↦ proj ε (fun i ↦ g i z)) (fun s ω ↦ proj ε (fun i ↦ I i s ω)) := by
  suffices hh : ∀ U : Finset ι,
      Compensated D (fun z ↦ ∑ i ∈ U, (if ε i then (1:ℝ) else -1) * g i z)
        (fun s ω ↦ ∑ i ∈ U, (if ε i then (1:ℝ) else -1) * I i s ω) from hh Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using Compensated.zero D
  | @insert i U hU ih =>
    by_cases he : ε i
    · simpa [Finset.sum_insert hU,he,Pi.add_def] using (hi i).add ih
    · simpa [Finset.sum_insert hU,he,Pi.sub_def,Pi.add_def,Pi.neg_def,sub_eq_add_neg,add_comm] using ih.sub (hi i)

theorem tail_proj_sum (hi : ∀ i, Compensated D (g i) (I i)) {r : ℝ≥0} {G : Set Ω}
    (hG : MeasurableSet[F r] G) (hg : ∀ i z, z.2.1 ≤ r → g i z = 0)
    (T : ℝ≥0) {ℓ : ℝ} (hl : 0 < ℓ) :
    ∑ ε, P (G ∩ {ω | ∃ s ≤ T, ℓ < |proj ε (fun i ↦ I i s ω)|}) ≤
      (Fintype.card (ι → Bool) : ℝ≥0∞) * 25 *
        ∫⁻ ω in G, min 1 (spent a (fun z ↦ Real.sqrt (∑ i, (g i z)^2) / ℓ) ω T) ∂P := by
  let v := fun (ε : ι → Bool) (z : Ω × Point) ↦ proj ε (fun i ↦ g i z) / ℓ
  have hv (ε) : MarkedPredictable F (v ε) :=
    Measurable.div (compensated_proj hi ε).predictable measurable_const
  have hb (ε) : P (G ∩ {ω | ∃ s ≤ T, ℓ < |proj ε (fun i ↦ I i s ω)|}) ≤
      25 * ∫⁻ ω in G, min 1 (spent a (v ε) ω T) ∂P := by
    apply (compensated_proj hi ε).tail_mask hG _ T hl
    intro z hz
    simp [proj,hg _ z hz]
  refine (Finset.sum_le_sum fun ε _ ↦ hb ε).trans ?_
  rw [← Finset.mul_sum,mul_comm _ (25:ℝ≥0∞),mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_finsetSum _ (fun ε _ ↦ risk_meas (hv ε) a T),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [mul_min_of_nonneg _ _ zero_le,mul_one]
  apply le_min
  · exact (Finset.sum_le_sum fun ε _ ↦ min_le_left ..).trans_eq (by simp)
  refine (Finset.sum_le_sum fun ε _ ↦ min_le_right ..).trans ?_
  unfold spent
  rw [← lintegral_finsetSum (f := fun ε p ↦ cost (v ε (ω,p))) _ (fun ε _ ↦ cost_cont.measurable.comp
    ((hv ε).measurable.comp (measurable_prodMk_left (x := ω)))),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun p ↦ sum_cost_proj (fun i ↦ g i (ω,p)) hl

end Unified.Stable
#print axioms Unified.Stable.compensated_proj
#print axioms Unified.Stable.tail_proj_sum
