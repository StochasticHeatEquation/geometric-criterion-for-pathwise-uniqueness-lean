import Unified.Local20.SingleState

/- Local namespace copy of Theory10.AdaptIntegral at 71c793e00,
used for adapted section integrals on the original filtration. -/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20.Single
variable {Ω X : Type*} [m : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {S : ℝ≥0} {ν : Measure X} {q : Ω × X → ℝ} {B : ℝ}

omit [IsProbabilityMeasure P] in
theorem complete_meas {g h : Ω → ℝ} (hg : Measurable[F S] g) (he : h =ᵐ[P] g) :
    Measurable[F S] h := by
  intro s hs
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hg hs)
    (he.mono fun ω hw => by simp only [mem_preimage,hw])

include P in
/-- Each section is known at S. Joint measurability is needed only
for the ambient sigma field. -/
theorem adapted_bounded [IsFiniteMeasure ν]
    (hq : Measurable q) (hh : ∀ᵐ x ∂ν, Measurable[F S] (fun ω => q (ω,x)))
    (hb : ∀ p, ‖q p‖ ≤ B) :
    Measurable[F S] (fun ω => ∫ x, q (ω,x) ∂ν) := by
  let Y := fun ω => ∫ x, q (ω,x) ∂ν
  let Z := P[Y | F S]
  let R := Y - Z
  have hi : Integrable q (P.prod ν) :=
    (integrable_const B).mono' hq.aestronglyMeasurable (ae_of_all _ hb)
  have yi : Integrable Y P := hi.integral_prod_left
  have zi : Integrable Z P := integrable_condExp
  have ri : Integrable R P := yi.sub zi
  have zm : StronglyMeasurable[F S] Z := stronglyMeasurable_condExp
  have hz : P[R | F S] =ᵐ[P] 0 := by
    have he := condExp_sub yi zi (F S)
    rw [condExp_of_stronglyMeasurable (F.le S) zm zi] at he
    exact he.trans (by simp [Z])
  have zero {g : Ω → ℝ} (hg : StronglyMeasurable[F S] g)
      (hi : Integrable (g * R) P) : ∫ ω, g ω * R ω ∂P = 0 := by
    change (∫ ω, (g * R) ω ∂P) = 0
    rw [← integral_condExp (F.le S)]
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
  apply complete_meas (P := P) zm.measurable
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (R ω)) h3).mp h4]
    with ω h
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h)

theorem adapted_integral [SigmaFinite ν]
    (hq : Measurable q) (hh : ∀ᵐ x ∂ν, Measurable[F S] (fun ω => q (ω,x)))
    (hi : ∀ᵐ ω ∂P, Integrable (fun x => q (ω,x)) ν) :
    Measurable[F S] (fun ω => ∫ x, q (ω,x) ∂ν) := by
  let v := fun (n : ℕ) (p : Ω × X) => if ‖q p‖ ≤ (n:ℝ) then q p else 0
  let Y := fun (n : ℕ) (ω : Ω) => ∫ x in spanningSets ν n, v n (ω,x) ∂ν
  have hv (n) : Measurable (v n) :=
    Measurable.ite (measurableSet_le hq.norm measurable_const) hq measurable_const
  have hm (n) : Measurable[F S] (Y n) := by
    let : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
    apply adapted_bounded (P := P) (B := (n:ℝ)) (hv n)
    · filter_upwards [ae_restrict_of_ae hh] with x hx
      let : MeasurableSpace Ω := F S
      exact Measurable.ite (measurableSet_le hx.norm measurable_const) hx measurable_const
    intro p
    unfold v
    split
    · assumption
    simp
  apply complete_meas (P := P) (Measurable.limsup hm)
  filter_upwards [hi] with ω hω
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

end Unified.Local20.Single
