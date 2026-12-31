import L44.FromBudgets

/-! Predictable versions of sectionwise measurable averages.
This adapts Local20.Single.adapted_bounded and R2.adapted_integral_cost
to arbitrary sub-sigma fields: these need not be complete. The output
agrees almost everywhere, with a measurable version on all paths. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Unified.DotTakeover.L44
variable {Ω X : Type*} {b : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace X]
    (hle : b ≤ m)
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure X} {q : Ω × X → ℝ} {B : ℝ}

include hle in
theorem bounded_version [IsFiniteMeasure ν]
    (hq : Measurable q) (hh : ∀ᵐ x ∂ν, Measurable[b] (fun ω => q (ω,x)))
    (hb : ∀ p, ‖q p‖ ≤ B) :
    ∃ W, Measurable[b] W ∧ (fun ω => ∫ x, q (ω,x) ∂ν) =ᵐ[P] W := by
  let Y := fun ω => ∫ x, q (ω,x) ∂ν
  let Z := P[Y | b]
  let R := Y - Z
  have hi : Integrable q (P.prod ν) :=
    (integrable_const B).mono' hq.aestronglyMeasurable (ae_of_all _ hb)
  have yi : Integrable Y P := hi.integral_prod_left
  have zi : Integrable Z P := integrable_condExp
  have ri : Integrable R P := yi.sub zi
  have zm : StronglyMeasurable[b] Z := stronglyMeasurable_condExp
  have hz : P[R | b] =ᵐ[P] 0 := by
    have he := condExp_sub yi zi (b)
    rw [condExp_of_stronglyMeasurable (hle) zm zi] at he
    exact he.trans (by simp [Z])
  have zero {g : Ω → ℝ} (hg : StronglyMeasurable[b] g)
      (hi : Integrable (g * R) P) : ∫ ω, g ω * R ω ∂P = 0 := by
    change (∫ ω, (g * R) ω ∂P) = 0
    rw [← integral_condExp (hle)]
    refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hg hi ri,hz] with ω he hω
    rw [he,Pi.mul_apply,hω,Pi.zero_apply,mul_zero]
  have hbY : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B * ν.real univ := by
    filter_upwards with ω
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hb (ω,x))
  have hbZ : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ B * ν.real univ := ae_bdd_norm_condExp_of_ae_bdd_norm hbY
  have h1 : Integrable (Y * R) P := ri.bdd_mul yi.aestronglyMeasurable hbY
  have h2 : Integrable (Z * R) P := ri.bdd_mul zi.aestronglyMeasurable hbZ
  have h3 : Integrable (R * R) P := by
    rw [show R * R = Y * R - Z * R from sub_mul Y Z R]
    exact h1.sub h2
  have he : (∫ ω, Y ω * R ω ∂P) = 0 := by
    have hp : Integrable (fun p => q p * R p.1) (P.prod ν) :=
      (ri.comp_fst ν).bdd_mul hq.aestronglyMeasurable (ae_of_all _ hb)
    simp only [Y,← integral_mul_const]
    rw [integral_integral_swap (f := fun ω x => q (ω,x) * R ω) hp]
    refine (integral_congr_ae ?_).trans (integral_zero X ℝ)
    filter_upwards [hh,hp.prod_left_ae] with x hm hi'
    exact zero hm.stronglyMeasurable hi'
  have h4 : ∫ ω, (R * R) ω ∂P = 0 := by
    rw [show R * R = Y * R - Z * R from sub_mul Y Z R]
    simp only [Pi.sub_apply,integral_sub h1 h2]
    exact sub_eq_zero.mpr (he.trans (zero zm h2).symm)
  refine ⟨Z,zm.measurable,?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (R ω)) h3).mp h4]
    with ω h
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h)


include hle in
theorem cost_version [SigmaFinite ν]
    (hq : Measurable q) (hh : ∀ᵐ x ∂ν, Measurable[b] (fun ω => q (ω,x))) :
    ∃ W, Measurable[b] W ∧ (fun ω => ∫⁻ x, ‖q (ω,x)‖ₑ ∂ν) =ᵐ[P] W := by
  let r := fun (n : ℕ) (p : Ω × X) => min ‖q p‖ (n : ℝ)
  let Y := fun (n : ℕ) (ω : Ω) => ∫ x in spanningSets ν n, r n (ω,x) ∂ν
  have hpos (n) (p) : 0 ≤ r n p := le_min (norm_nonneg _) (Nat.cast_nonneg _)
  have hb (n) (p) : ‖r n p‖ ≤ (n:ℝ) := by
    rw [Real.norm_of_nonneg (hpos n p)]
    exact min_le_right _ _
  have hm (n) : Measurable (r n) := hq.norm.min measurable_const
  have hy (n) : ∃ W, Measurable[b] W ∧ Y n =ᵐ[P] W := by
    let : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
    apply bounded_version hle (P := P) (hm n) _ (hb n)
    filter_upwards [ae_restrict_of_ae hh] with x hx
    let : MeasurableSpace Ω := b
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
    let : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
    have hi : Integrable (fun x => r n (ω,x)) (ν.restrict (spanningSets ν n)) :=
      (integrable_const (n:ℝ)).mono' ((hm n).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun x => hb n (ω,x))
    unfold g Y
    rw [lintegral_indicator (measurableSet_spanningSets ν n),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => hpos n (ω,x))]
  choose W hw eq using hy
  rw [e]
  refine ⟨fun ω => ⨆ n, ENNReal.ofReal (W n ω),?_,?_⟩
  · let : MeasurableSpace Ω := b
    exact Measurable.iSup fun n => (hw n).ennreal_ofReal
  filter_upwards [ae_all_iff.mpr eq] with ω h
  exact iSup_congr fun n => congrArg ENNReal.ofReal (h n)

include hle in
theorem real_version [SigmaFinite ν]
    (hq : Measurable q) (hh : ∀ᵐ x ∂ν, Measurable[b] (fun ω => q (ω,x))) :
    ∃ W, Measurable[b] W ∧ (fun ω => ∫ x, q (ω,x) ∂ν) =ᵐ[P] W := by
  let v := fun (n : ℕ) (p : Ω × X) => if ‖q p‖ ≤ (n:ℝ) then q p else 0
  let Y := fun (n : ℕ) (ω : Ω) => ∫ x in spanningSets ν n, v n (ω,x) ∂ν
  have hv (n) : Measurable (v n) :=
    Measurable.ite (measurableSet_le hq.norm measurable_const) hq measurable_const
  have hm (n) : ∃ W, Measurable[b] W ∧ Y n =ᵐ[P] W := by
    let : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
    apply bounded_version hle (P := P) (B := (n:ℝ)) (hv n)
    · filter_upwards [ae_restrict_of_ae hh] with x hx
      let : MeasurableSpace Ω := b
      exact Measurable.ite (measurableSet_le hx.norm measurable_const) hx measurable_const
    intro p
    unfold v
    split
    · assumption
    simp
  choose W hw eq using hm
  obtain ⟨A,ha,e⟩ := cost_version (P := P) hle hq hh
  refine ⟨fun ω => if A ω < ∞ then limsup (fun n => W n ω) atTop else 0,?_,?_⟩
  · let : MeasurableSpace Ω := b
    exact Measurable.ite (measurableSet_lt ha measurable_const) (Measurable.limsup hw) measurable_const
  filter_upwards [e,ae_all_iff.mpr eq] with ω hA hW
  have hi : Integrable (fun x => q (ω,x)) ν ↔ A ω < ∞ := by
    rw [Integrable,hasFiniteIntegral_iff_eNorm,hA]
    exact and_iff_right ((hq.comp measurable_prodMk_left).aestronglyMeasurable)
  by_cases hω : Integrable (fun x => q (ω,x)) ν
  swap
  · rw [integral_undef hω,ite_eq_right (mt hi.mpr hω)]
  rw [ite_eq_left (hi.mp hω),show (fun n => W n ω) = (fun n => Y n ω) from
    funext fun n => (hW n).symm]
  have ht : Tendsto (fun n => Y n ω) atTop (nhds (∫ x, q (ω,x) ∂ν)) := by
    simp only [Y,← integral_indicator (measurableSet_spanningSets ν _)]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖q (ω,x)‖) _ hω.norm _
    · filter_upwards with x
      obtain ⟨k,hk⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets ν) x
      obtain ⟨j,hj⟩ := exists_nat_gt ‖q (ω,x)‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hm
      rw [indicator_of_mem (monotone_spanningSets ν hn hk)]
      simp only [v,ite_eq_left (hj.le.trans (Nat.cast_le.mpr hm))]
    · intro n
      exact (((hv n).comp measurable_prodMk_left).indicator
        (measurableSet_spanningSets ν n)).aestronglyMeasurable
    intro n
    filter_upwards with x
    by_cases hx : x ∈ spanningSets ν n
    · rw [indicator_of_mem hx]
      unfold v
      split <;> simp
    simp [hx]
  exact ht.limsup_eq.symm


end Unified.DotTakeover.L44
