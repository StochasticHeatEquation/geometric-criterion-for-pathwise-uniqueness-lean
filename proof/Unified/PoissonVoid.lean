import Unified.PoissonBudget
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

theorem void_fatou {bad : Set Ω}
    (h : ∀ K : ℝ≥0∞, K ≠ 0 → K ≠ ∞ → ∃ V : ℕ → Ω → ℝ≥0∞,
      (∀ n, AEMeasurable (V n) P) ∧ (∀ n, (∫⁻ ω, V n ω ∂P) ≤ K) ∧
      ∀ᵐ ω ∂P, ω ∈ bad → ∀ᶠ n in atTop, K^2 ≤ V n ω) : P bad = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  let K := (ε : ℝ≥0∞)⁻¹
  have h0 : K ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
  have ht : K ≠ ∞ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hε.ne')
  obtain ⟨V,hm,hv,hb⟩ := h K h0 ht
  let L := fun ω => liminf (fun n => V n ω) atTop
  have hl : (∫⁻ ω, L ω ∂P) ≤ K :=
    (lintegral_liminf_le' hm).trans ((liminf_le_limsup).trans
      (limsup_le_of_le (h := Eventually.of_forall hv)))
  have he : P bad ≤ P {ω | K^2 ≤ L ω} := by
    apply measure_mono_ae
    filter_upwards [hb] with ω hw
    exact fun hω => le_liminf_of_le (h := hw hω)
  have h2 : K^2 ≠ ∞ := by finiteness
  refine he.trans ((meas_ge_le_lintegral_div (AEMeasurable.liminf hm)
    (pow_ne_zero 2 h0) h2).trans ?_)
  rw [ENNReal.div_le_iff (pow_ne_zero 2 h0) h2, sq, ← mul_assoc]
  rw [show (ε:ℝ≥0∞) * K = 1 from ENNReal.mul_inv_cancel (by exact_mod_cast hε.ne')
    ENNReal.coe_ne_top, one_mul]
  exact hl

def exhaustion (a : Index) (n : ℕ) : Window a :=
  ⟨spanningSets (intensity a) n, measurableSet_spanningSets _ _, (measure_spanningSets_lt_top _ _).ne⟩

theorem eventually_large {V : Set Point} (h : intensity a V = ∞)
    {K : ℝ≥0∞} (hk : K ≠ ∞) :
    ∀ᶠ n in atTop, K ≤ intensity a (V ∩ (exhaustion a n).carrier) := by
  have hm : Monotone (fun n => V ∩ spanningSets (intensity a) n) :=
    fun _ _ h => inter_subset_inter_right _ (monotone_spanningSets _ h)
  have he : K < ⨆ n, intensity a (V ∩ spanningSets (intensity a) n) := by
    rw [← hm.measure_iUnion, ← inter_iUnion, iUnion_spanningSets, inter_univ, h]
    exact lt_top_iff_ne_top.mpr hk
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp he
  filter_upwards [eventually_ge_atTop n] with k hnk
  exact hn.le.trans (measure_mono (hm hnk))

theorem predictable_window {E : Set (Ω × Point)}
    (h : MarkedPredictable F (E.indicator (fun _ => (1:ℝ)))) (S : Window a) :
    MarkedPredictable F ((E ∩ (univ ×ˢ S.carrier)).indicator (fun _ => (1:ℝ))) := by
  rw [inter_comm, ← indicator_indicator]
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro s
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
    ext p
    simp
  have hw : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
    (ht.comp measurable_fst).prodMk measurable_snd
  have hs : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ univ ×ˢ S.carrier} := by
    simpa only [mem_prod, mem_univ, true_and, preimage] using hw S.measurable
  exact Measurable.indicator h hs

theorem capped_second (D : MarkedPRM a P F) {U : Set (Ω × Point)}
    (h : MarkedPredictable F (U.indicator (fun _ => (1:ℝ))))
    (hf : MemLp (U.indicator (fun _ => (1:ℝ))) 2 (P.prod (intensity a)))
    {K : ℝ≥0∞} (hb : ∀ ω, intensity a (Prod.mk ω ⁻¹' U) ≤ K) :
    (∫⁻ ω, ENNReal.ofReal ((D.predictableIntegral h hf ω)^2) ∂P) ≤ K := by
  have hm : MeasurableSet U := by
    convert measurableSet_eq_fun h.measurable (measurable_const (a := (1:ℝ))) using 1
    ext z
    by_cases hz : z ∈ U <;> simp [hz,indicator]
  have hle : (P.prod (intensity a)) U ≤ K := by
    rw [Measure.prod_apply hm]
    exact (lintegral_mono hb).trans_eq (by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp (D.predictableIntegral h hf)).integrable_sq
    (ae_of_all _ fun ω => sq_nonneg _), D.predictable_isometry]
  have he : (fun z => U.indicator (fun _ => (1:ℝ)) z ^ 2) = U.indicator 1 := by
    ext z
    by_cases hz : z ∈ U <;> simp [hz,indicator]
  rw [he, integral_indicator_one hm, measureReal_def]
  exact ENNReal.ofReal_toReal_le.trans hle
end Unified.Stable
