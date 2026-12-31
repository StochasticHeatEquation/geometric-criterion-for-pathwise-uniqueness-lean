import Unified.Local16.HitOscillationTail14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
namespace SHEG14.FirstHit
open Unified Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u v0 : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {n : ℕ} {v : Fin n → ℝ≥0} {H : Fin n → Set Ω} {T U : ℝ≥0} {d : ℝ}

def hitWeight (H : Fin n → Set Ω) (W : Fin n → Ω → ℝ≥0∞) (ω : Ω) :=
  ∑ i, (first H i).indicator (W i) ω

theorem hitWeight_miss (W : Fin n → Ω → ℝ≥0∞) {ω : Ω} (hω : ω ∉ hit H) :
    hitWeight H W ω = 0 := by
  unfold hitWeight
  apply Finset.sum_eq_zero
  intro i _
  exact indicator_of_notMem (fun hi => hω (mem_iUnion.mpr ⟨i,(show ω ∈ first H i from hi).1⟩)) _

theorem hitWeight_first (W : Fin n → Ω → ℝ≥0∞) {i : Fin n} {ω : Ω} (hω : ω ∈ first H i) :
    hitWeight H W ω = W i ω := by
  classical
  rw [hitWeight,Finset.sum_eq_single i]
  · exact indicator_of_mem hω _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => (disjoint_left.mp (first_disjoint H hji)) hj hω) _
  · simp

theorem hitWeight_le_one (W : Fin n → Ω → ℝ≥0∞) (hW : ∀ i ω, W i ω ≤ 1) :
    ∀ ω, hitWeight H W ω ≤ 1 := by
  intro ω
  by_cases h : ω ∈ hit H
  · rw [← first_union H] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [hitWeight_first W hi]
    exact hW i ω
  · simp [hitWeight_miss W h]

theorem hitWeight_integral (hH : ∀ i, MeasurableSet (first H i))
    (W : Fin n → Ω → ℝ≥0∞) (hW : ∀ i, Measurable (W i)) :
    (∫⁻ ω, hitWeight H W ω ∂Q) = ∑ i, ∫⁻ ω in first H i, W i ω ∂Q := by
  unfold hitWeight
  rw [lintegral_finsetSum _ (fun i _ => (hW i).indicator (hH i))]
  · apply Finset.sum_congr rfl
    intro i _
    exact lintegral_indicator (hH i) (W i)


theorem hitWeight_threshold (hH : ∀ i, MeasurableSet (first H i))
    (W : Fin n → Ω → ℝ≥0∞) (hW : ∀ i, Measurable (W i))
    {K : ℝ≥0∞} (hK : ∀ i ω, ω ∈ first H i → K ≤ W i ω) :
    K * Q (hit H) ≤ ∫⁻ ω, hitWeight H W ω ∂Q := by
  rw [hitWeight_integral hH W hW]
  have he : Q (hit H) = ∑ i, Q (first H i) := by
    simpa only [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
      first_integral Q hH (fun _ => (1:ℝ≥0∞))
  rw [he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = ∫⁻ ω in first H i, K ∂Q := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    _ ≤ _ := lintegral_mono_ae ((ae_restrict_mem (hH i)).mono fun ω hw => hK i ω hw)

theorem hit_retention_aggregate (hx : Adapted F X) (hy : Adapted F Y)
    (hX : RegularizedBounds.Heat P F μ X u) (hY : RegularizedBounds.Heat P F ν Y v0)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (hm : Martingale (ratio X Y d) F P)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i < T) (hT : T ≤ U) {q R : ℝ} (hq : 0 < q) (hR : 8 ≤ R)
    (hshort : ∀ i, (T:ℝ)-v i ≤ 2*q) (x : ℝ) :
    let Q := Bias.law P (ratio X Y d) U
    let Ws := fun i => normalized X Y (v i) (testOne (Metric.ball x (R*Real.sqrt q/2)))
    (1/2 : ℝ≥0∞) * (∫⁻ ω, hitWeight H Ws ω ∂Q) ≤
      ∫⁻ ω in hit H, normalized X Y T (testOne (Metric.ball x (3*R*Real.sqrt q/4))) ω ∂Q := by
  let Q := Bias.law P (ratio X Y d) U
  let B0 := Metric.ball x (R*Real.sqrt q/2)
  let B1 := Metric.ball x (3*R*Real.sqrt q/4)
  let Ws := fun i => normalized X Y (v i) (testOne B0)
  have hB0 : Measurable (testOne B0) := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hB1 : Measurable (testOne B1) := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hf (i : Fin n) : MeasurableSet (first H i) := F.le _ _ (first_meas hv hH i)
  have hmW (i : Fin n) : Measurable (Ws i) :=
    (norm_meas hx hy ho (s:=v i) hB0).mono (F.le _) le_rfl
  change _ ≤ _
  rw [hitWeight_integral hf Ws hmW,Finset.mul_sum,first_integral Q hf]
  apply Finset.sum_le_sum
  intro i _
  have he := actual_normalized_heat hx hy hX hY ho hd hm (hvt i) hT (first_meas hv hH i) hB1
  change _ = _ at he
  rw [he,← lintegral_const_mul' _ _ (by norm_num : (1/2 : ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono (normalized_retention X Y (v i) hq
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hvt i).le)) (hshort i) hR x)

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.hitWeight_integral
#print axioms SHEG14.FirstHit.hitWeight_threshold
#print axioms SHEG14.FirstHit.hit_retention_aggregate
