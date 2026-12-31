import Unified.Local16.HitActualHeat14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {s T U : ℝ≥0} {A E O : Set Ω} {Z : ℝ≥0 → Ω → ℝ}
    {n : ℕ} {v : Fin n → ℝ≥0} {p : ℝ≥0∞}

/-- Turn the ordinary conditional event probability bound into the very
same bound with a nonnegative original past likelihood inside the integral.
This uses only the past measurable events, not independence under Q. -/
theorem weighted_tail_event (hA : MeasurableSet[F s] A) (hE : MeasurableSet E)
    (hp : p ≠ ∞) {g : Ω → ℝ≥0∞} (hg : Measurable[F s] g)
    (htail : ∀ B : Set Ω, MeasurableSet[F s] B → B ⊆ A → P (B ∩ E) ≤ p * P B) :
    (∫⁻ ω in A ∩ E, g ω ∂P) ≤ p * ∫⁻ ω in A, g ω ∂P := by
  have he : (P.restrict (A ∩ E)).trim (F.le s) ≤ p • (P.restrict A).trim (F.le s) := by
    apply Measure.le_iff.mpr
    intro B hB
    rw [trim_measurableSet_eq _ hB,Measure.smul_apply,smul_eq_mul,trim_measurableSet_eq _ hB,
      Measure.restrict_apply (F.le _ _ hB),Measure.restrict_apply (F.le _ _ hB)]
    exact (by simpa only [inter_assoc] using htail (B∩A) (hB.inter hA) inter_subset_right)
  rw [← lintegral_trim (F.le s) hg,← lintegral_trim (F.le s) hg]
  refine (lintegral_mono' he le_rfl).trans_eq ?_
  rw [lintegral_smul_measure,smul_eq_mul]

def oscGrid (Z : ℝ≥0 → Ω → ℝ) (v : Fin n → ℝ≥0) (T : ℝ≥0) : Set Ω :=
  ⋃ i, {ω | 2 * Z (v i) ω < Z T ω}

theorem oscGrid_meas (hm : Martingale Z F P) (hv : ∀ i, v i ≤ T) :
    MeasurableSet[F T] (oscGrid Z v T) := by
  exact MeasurableSet.iUnion fun i =>
    measurableSet_lt (measurable_const.mul ((hm.1 (v i)).measurable.mono (F.mono (hv i)) le_rfl))
      (hm.1 T).measurable

def oscLog (Z : ℝ≥0 → Ω → ℝ) (r T : ℝ≥0) : Set Ω :=
  {ω | ∃ s ∈ Icc r T, ∃ t ∈ Icc r T, Real.log 2 < Real.log (Z t ω)-Real.log (Z s ω)}

theorem oscGrid_subset (Q : Measure Ω) {r : ℝ≥0}
    (hv : ∀ i, v i ∈ Icc r T)
    (hpos : ∀ᵐ ω ∂Q, ∀ t ∈ Icc r T, 0 < Z t ω) :
    oscGrid Z v T ≤ᵐ[Q] oscLog Z r T := by
  filter_upwards [hpos] with ω hω hhit
  obtain ⟨i,hi⟩ := mem_iUnion.mp hhit
  have hrT : T ∈ Icc r T := ⟨(hv i).1.trans (hv i).2,le_rfl⟩
  have hp := hω (v i) (hv i)
  have hq := Real.log_lt_log (mul_pos (by norm_num : (0:ℝ) < 2) hp) hi
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at hq
  exact ⟨v i,hv i,T,hrT,by linarith⟩

theorem bias_event_lintegral (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω) (hTU : T ≤ U) (hA : MeasurableSet[F T] A) :
    Bias.law P Z U A = ∫⁻ ω in A, ENNReal.ofReal (Z T ω) ∂P := by
  rw [Bias.event hm hn hTU hA,
    ofReal_integral_eq_lintegral_ofReal (hm.integrable T).integrableOn
      (ae_restrict_of_ae (hn.mono fun _ h => h T))]

/-- Apply the likelihood ratio bound on the complement of the oscillation
event before removing that event under the ordinary law. -/
theorem high_event_bias (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω)
    (hs : s ≤ T) (hTU : T ≤ U)
    (hA : MeasurableSet[F s] A) (hE : MeasurableSet[F T] E) (hO : MeasurableSet[F T] O)
    (hratio : ∀ ω ∉ O, Z T ω ≤ 2*Z s ω)
    (hp : p ≠ ∞) (htail : ∀ B : Set Ω, MeasurableSet[F s] B → B ⊆ A → P (B ∩ E) ≤ p * P B) :
    let Q := Bias.law P Z U
    Q ((A∩E)\O) ≤ (2*p) * Q A := by
  let Q := Bias.law P Z U
  have hset : MeasurableSet[F T] ((A∩E)\O) := ((F.mono hs _ hA).inter hE).diff hO
  have hz : Measurable[F s] (fun ω => ENNReal.ofReal (Z s ω)) := (hm.1 s).measurable.ennreal_ofReal
  have h1 : (∫⁻ ω in ((A∩E)\O), ENNReal.ofReal (Z T ω) ∂P) ≤
      2 * (∫⁻ ω in A∩E, ENNReal.ofReal (Z s ω) ∂P) := by
    have hpoint : ∀ᵐ ω ∂P.restrict ((A∩E)\O),
        ENNReal.ofReal (Z T ω) ≤ 2 * ENNReal.ofReal (Z s ω) := by
      filter_upwards [ae_restrict_mem (F.le _ _ hset)] with ω hw
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (hratio ω hw.2)
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    exact mul_le_mul_right (lintegral_mono' (Measure.restrict_mono sdiff_subset le_rfl) le_rfl) _
  change _ ≤ _
  rw [bias_event_lintegral hm hn hTU hset, bias_event_lintegral hm hn (hs.trans hTU) hA]
  exact h1.trans ((mul_le_mul_right (weighted_tail_event hA (F.le _ _ hE) hp hz htail) 2).trans_eq
    (by rw [mul_assoc]))

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.weighted_tail_event
#print axioms SHEG14.FirstHit.oscGrid_subset
#print axioms SHEG14.FirstHit.high_event_bias
