import Unified.BridgeFiniteIntegral
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Variation and maximal bounds for compensated finite-window primitives. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Stable
variable {a : Index} {N : Measure Point} {f : Point → ℝ}

namespace MarkedPRM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (A : Window a)
    {g : Ω × Point → ℝ} (h : MarkedPredictable F g) {B : ℝ}
    (hB : ∀ z, ‖g z‖ ≤ B) (hS : ∀ z, z.2 ∉ A.carrier → g z = 0)

def rawBudget (g : Ω × Point → ℝ) (ω : Ω) :=
  (∫ q, |g (ω,q)| ∂D.N ω) + ∫ q, |g (ω,q)| ∂intensity a

theorem rawBudget_nonneg (g : Ω × Point → ℝ) (ω : Ω) : 0 ≤ D.rawBudget g ω :=
  add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)

include h hB hS

theorem finite_integrable (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable g (P.prod (intensity a)) := by
  have hf : (P.prod (intensity a)) (univ ×ˢ A.carrier) ≠ ∞ :=
    CountProof.product_fin A Subset.rfl
  have hm : MeasurableSet ((univ : Set Ω) ×ˢ A.carrier) := MeasurableSet.univ.prod A.measurable
  have hi : Integrable ((univ ×ˢ A.carrier).indicator (fun _ ↦ B)) (P.prod (intensity a)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  refine hi.mono' h.measurable.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z.2 ∈ A.carrier
  · simpa [hz] using hB z
  · simp [hz,hS z hz]

theorem raw_abs_le : ∀ᵐ ω ∂P, ∀ t, |raw a (D.N ω) (fun q ↦ g (ω,q)) t| ≤ D.rawBudget g ω := by
  filter_upwards [CountProof.N_fin D A] with ω hn t
  have he (M : Measure Point) (hm : M A.carrier ≠ ∞) :
      |∫ q in {q : Point | q.1 ≤ t}, g (ω,q) ∂M| ≤ ∫ q, |g (ω,q)| ∂M :=
    abs_integral_le_integral_abs.trans (setIntegral_le_integral
      (finite_section A h hB hS ω hm).abs (ae_of_all _ fun _ ↦ abs_nonneg _))
  exact (abs_sub _ _).trans (add_le_add (he _ hn) (he _ A.finite))

theorem raw_budget :
    Integrable (D.rawBudget g) P ∧
    (∫ ω, D.rawBudget g ω ∂P) = 2 * ∫ z, |g z| ∂P.prod (intensity a) := by
  have ha : MarkedPredictable F (fun z ↦ |g z|) := continuous_abs.measurable.comp h
  have hb : ∀ z, ‖|g z|‖ ≤ B := by intro z; simpa only [Real.norm_eq_abs,abs_abs] using hB z
  have hs : ∀ z, z.2 ∉ A.carrier → |g z| = 0 := fun z hz ↦ by simp [hS z hz]
  have hf := finite_memLp (P := P) A ha hb hs
  have hi := (finite_integrable A h hB hS P).abs
  have hν := hi.integral_prod_left
  have hj := (Lp.memLp (D.predictableIntegral ha hf)).integrable one_le_two
  have hiN : Integrable (fun ω ↦ ∫ q, |g (ω,q)| ∂D.N ω) P := by
    refine (hj.add hν).congr ?_
    filter_upwards [D.integral_finite A ha hb hs hf] with ω he
    simp only [Pi.add_apply,he,sub_add_cancel]
  refine ⟨hiN.add hν, ?_⟩
  have he := (integral_congr_ae (D.integral_finite A ha hb hs hf)).symm.trans
    (D.predictable_centered ha hf)
  rw [integral_sub hiN hν] at he
  unfold rawBudget
  rw [integral_add hiN hν, integral_prod _ hi,sub_eq_zero.mp he,two_mul]

theorem raw_budget_lintegral :
    (∫⁻ ω, ENNReal.ofReal (D.rawBudget g ω) ∂P) =
      2 * ∫⁻ z, ‖g z‖ₑ ∂P.prod (intensity a) := by
  obtain ⟨hi,he⟩ := D.raw_budget A h hB hS
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (D.rawBudget_nonneg g)),he,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal (finite_integrable A h hB hS P).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _)]
  simp_rw [Real.eNorm_eq_ofReal_abs]

theorem raw_maximal (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < |raw a (D.N ω) (fun q ↦ g (ω,q)) t|} ≤
      (2 * ∫⁻ z, ‖g z‖ₑ ∂P.prod (intensity a)) / ENNReal.ofReal ε := by
  rw [← D.raw_budget_lintegral A h hB hS]
  refine le_trans (measure_mono_ae ?_) (meas_ge_le_lintegral_div
    (D.raw_budget A h hB hS).1.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top)
  filter_upwards [D.raw_abs_le A h hB hS] with ω hw
  rintro ⟨t,_,ht⟩
  exact ENNReal.ofReal_le_ofReal (ht.le.trans (hw t))
end MarkedPRM

theorem cumulative_variation (hi : Integrable f N) {u : ℕ → ℝ≥0} (hu : Monotone u) (n : ℕ) :
    (∑ i ∈ Finset.range n, |(∫ q in {q : Point | q.1 ≤ u (i+1)}, f q ∂N) -
      ∫ q in {q : Point | q.1 ≤ u i}, f q ∂N|) ≤ ∫ q, |f q| ∂N := by
  let S := fun i ↦ {q : Point | q.1 ≤ u i}
  let L := fun i ↦ ∫ q in S i, |f q| ∂N
  have he (i : ℕ) : |(∫ q in S (i+1), f q ∂N) - ∫ q in S i, f q ∂N| ≤ L (i+1) - L i := by
    have hs : S i ⊆ S (i+1) := fun _ h ↦ le_trans h (hu (Nat.le_succ _))
    have hm : MeasurableSet (S i) := measurableSet_le measurable_fst measurable_const
    unfold L
    rw [← setIntegral_sdiff hm hi.integrableOn hs, ← setIntegral_sdiff hm hi.abs.integrableOn hs]
    exact abs_integral_le_integral_abs
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ ↦ he i)).trans ?_
  rw [Finset.sum_range_sub]
  exact (sub_le_self _ (integral_nonneg fun _ ↦ abs_nonneg _)).trans
    (setIntegral_le_integral hi.abs (ae_of_all _ fun _ ↦ abs_nonneg _))

theorem raw_total_variation (hi : Integrable f N) (hj : Integrable f (intensity a)) :
    eVariationOn (raw a N f) univ ≤
      ENNReal.ofReal ((∫ q, |f q| ∂N) + ∫ q, |f q| ∂intensity a) := by
  apply iSup_le
  rintro ⟨n,u,hu,_⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add (cumulative_variation hi hu n) (cumulative_variation hj hu n))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold raw
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

namespace MarkedPRM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (A : Window a)
    {g : Ω × Point → ℝ} (h : MarkedPredictable F g) {B : ℝ}
    (hB : ∀ z, ‖g z‖ ≤ B) (hS : ∀ z, z.2 ∉ A.carrier → g z = 0)
include h hB hS
theorem raw_variation :
    (∫⁻ ω, eVariationOn (raw a (D.N ω) (fun q ↦ g (ω,q))) univ ∂P) ≤
      2 * ∫⁻ z, ‖g z‖ₑ ∂P.prod (intensity a) := by
  rw [← D.raw_budget_lintegral A h hB hS]
  apply lintegral_mono_ae
  filter_upwards [CountProof.N_fin D A] with ω hn
  exact raw_total_variation (finite_section A h hB hS ω hn)
    (finite_section A h hB hS ω A.finite)
end MarkedPRM
end Unified.Stable
