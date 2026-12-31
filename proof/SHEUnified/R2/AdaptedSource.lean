import Unified.Theory10.Source

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10

/-- No integrability assumption is needed for the cost. The event of
finite cost is already known at the deterministic time S. -/
theorem adapted_integral_cost
    {Ω X : Type*} [m : MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {S : ℝ≥0} {ν : Measure X} [SigmaFinite ν] {q : Ω × X → ℝ}
    (hq : Measurable q) (hh : ∀ᵐ x ∂ν, Measurable[F S] (fun ω => q (ω,x))) :
    Measurable[F S] (fun ω => ∫⁻ x, ‖q (ω,x)‖ₑ ∂ν) := by
  let r := fun (n : ℕ) (p : Ω × X) => min ‖q p‖ (n : ℝ)
  let Y := fun (n : ℕ) (ω : Ω) => ∫ x in spanningSets ν n, r n (ω,x) ∂ν
  have hpos (n) (p) : 0 ≤ r n p := le_min (norm_nonneg _) (Nat.cast_nonneg _)
  have hb (n) (p) : ‖r n p‖ ≤ (n:ℝ) := by
    rw [Real.norm_of_nonneg (hpos n p)]
    exact min_le_right _ _
  have hm (n) : Measurable (r n) := hq.norm.min measurable_const
  have hy (n) : Measurable[F S] (Y n) := by
    letI : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
    apply adapted_bounded (P := P) (hm n) _ (hb n)
    filter_upwards [ae_restrict_of_ae hh] with x hx
    letI : MeasurableSpace Ω := F S
    exact hx.norm.min measurable_const
  have e : (fun ω => ∫⁻ x, ‖q (ω,x)‖ₑ ∂ν) = fun ω => ⨆ n, ENNReal.ofReal (Y n ω) := by
    funext ω
    let g := fun (n : ℕ) (x : X) =>
      (spanningSets ν n).indicator (fun z => ENNReal.ofReal (r n (ω,z))) x
    have mg (n) : Measurable (g n) :=
      ((hm n).comp measurable_prodMk_left).ennreal_ofReal.indicator
        (measurableSet_spanningSets ν n)
    have hg : Monotone g := by
      intro i j hij x
      by_cases hx : x ∈ spanningSets ν i
      · rw [show g i x = _ from indicator_of_mem hx
            (fun z => ENNReal.ofReal (r i (ω,z))),
          show g j x = _ from indicator_of_mem (monotone_spanningSets ν hij hx)
            (fun z => ENNReal.ofReal (r j (ω,z)))]
        exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))
      unfold g
      rw [indicator_of_notMem hx]
      exact bot_le
    have eg : (fun x => ‖q (ω,x)‖ₑ) = fun x => ⨆ n, g n x := by
      funext x
      have hnorm : ENNReal.ofReal ‖q (ω,x)‖ = ‖q (ω,x)‖ₑ := by
        rw [Real.norm_eq_abs,Real.eNorm_eq_ofReal_abs]
      apply le_antisymm
      · obtain ⟨k,hk⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets ν) x
        obtain ⟨j,hj⟩ := exists_nat_gt ‖q (ω,x)‖
        apply le_iSup_of_le (max k j)
        unfold g
        rw [indicator_of_mem (monotone_spanningSets ν (le_max_left k j) hk)]
        unfold r
        rw [min_eq_left (hj.le.trans (Nat.cast_le.mpr (le_max_right k j))),hnorm]
      apply iSup_le
      intro i
      unfold g
      by_cases hi : x ∈ spanningSets ν i
      · rw [indicator_of_mem hi,← hnorm]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      rw [indicator_of_notMem hi]
      exact bot_le
    rw [eg,lintegral_iSup mg hg]
    apply iSup_congr
    intro n
    letI : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
    have hi : Integrable (fun x => r n (ω,x)) (ν.restrict (spanningSets ν n)) :=
      (integrable_const (n:ℝ)).mono' ((hm n).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun x => hb n (ω,x))
    unfold g Y
    rw [lintegral_indicator (measurableSet_spanningSets ν n),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => hpos n (ω,x))]
  rw [e]
  letI : MeasurableSpace Ω := F S
  exact Measurable.iSup fun n => (hy n).ennreal_ofReal

/-- Measurability of the real-valued Bochner integral on every sample.
The value on the nonintegrability event is only Lean's default value.
Finiteness of a genuine mild pairing is not inferred from that convention. -/
theorem adapted_integral_unrestricted
    {Ω X : Type*} [m : MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {S : ℝ≥0} {ν : Measure X} [SigmaFinite ν] {q : Ω × X → ℝ}
    (hq : Measurable q) (hh : ∀ᵐ x ∂ν, Measurable[F S] (fun ω => q (ω,x))) :
    Measurable[F S] (fun ω => ∫ x, q (ω,x) ∂ν) := by
  let A := {ω | (∫⁻ x, ‖q (ω,x)‖ₑ ∂ν) < ∞}
  have hm0 := adapted_integral_cost (P := P) (F := F) (S := S) hq hh
  have hm : MeasurableSet[F S] A := by
    letI : MeasurableSpace Ω := F S
    exact measurableSet_lt hm0 measurable_const
  have ha : MeasurableSet A := F.le S _ hm
  have hmem (ω) : ω ∈ A ↔ Integrable (fun x => q (ω,x)) ν := by
    refine ⟨fun hw => ⟨(hq.comp measurable_prodMk_left).aestronglyMeasurable,hw⟩,
      fun hw => hw.2⟩
  let r := (Prod.fst ⁻¹' A : Set (Ω × X)).indicator q
  have he (ω : Ω) (x : X) : r (ω,x) = A.indicator (fun w => q (w,x)) ω := by
    by_cases hw : ω ∈ A <;> simp [r,hw]
  have hik (ω) : Integrable (fun x => r (ω,x)) ν := by
    by_cases hw : ω ∈ A
    · simpa only [he,indicator_of_mem hw] using (hmem ω).mp hw
    simp only [he,indicator_of_notMem hw]
    exact integrable_zero _ _ _
  have hh' : ∀ᵐ x ∂ν, Measurable[F S] (fun ω => r (ω,x)) := by
    filter_upwards [hh] with x hx
    letI : MeasurableSpace Ω := F S
    simp only [he]
    exact hx.indicator hm
  have hy := adapted_integral (P := P) (F := F) (S := S)
    (hq.indicator (measurable_fst ha)) hh' (ae_of_all _ hik)
  have e : (fun ω => ∫ x, q (ω,x) ∂ν) = fun ω => ∫ x, r (ω,x) ∂ν := by
    funext ω
    by_cases hw : ω ∈ A
    · simp only [he,indicator_of_mem hw]
    rw [integral_undef (mt (hmem ω).mpr hw)]
    simp [he,hw]
  rw [e]
  exact hy

theorem adapted_source_value
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {S T : ℝ≥0} (hs : S ≤ T)
    {q : Ω × ℝ≥0 × ℝ → ℝ} (hq : Measurable q)
    (hknown : ∀ᵐ p ∂box T univ, Measurable[F p.1] (fun ω => q (ω,p)))
    {f : ℝ≥0 × ℝ → ℝ} (hf : Measurable f) :
    Measurable[F S] (sourceRead S f q) := by
  letI := box_sigma S univ
  refine adapted_integral_unrestricted (P := P) (F := F) (S := S) (ν := box S univ)
    (hq.mul (hf.comp measurable_snd)) ?_
  filter_upwards [ae_mono (box_mono hs univ) hknown,
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp ht
  exact (hp.mono (F.mono ht.1.2) le_rfl).mul_const (f p)

end SHEUnified.R2

