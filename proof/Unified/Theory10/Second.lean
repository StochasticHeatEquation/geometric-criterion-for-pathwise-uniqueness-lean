import Unified.Theory10.HilbertPaths

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)

def box (S : ℝ≥0) (U : Set ℝ) := timeSpace.restrict (Ioc 0 S ×ˢ U)
def second (a : Index) (M : ℝ) := ∫⁻ z in Ioc 0 M, ‖z‖ₑ ^ 2 ∂marks a

theorem sq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : Integrable (fun x => f x ^ 2) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

include hm in
theorem second_fin (a : Index) : second a M ≠ ∞ := by
  have hz : IntegrableOn (fun z => z ^ 2) (Ioc 0 M) (marks a) :=
    (small_square a (show 0 < M + 1 by positivity)).mono_set
      (fun _ hp => ⟨hp.1,lt_of_le_of_lt hp.2 (lt_add_one _)⟩)
  exact (sq_lintegral (f := id) hz).trans_ne ENNReal.ofReal_ne_top

include hu hm in
theorem factor_square (a : Index) (f : ℝ≥0 × ℝ → ℝ) (hf : Measurable f) :
    (∫⁻ p, ‖markPart S U (Ioc 0 M) (fun _ : Unit => f) ((),p)‖ₑ ^ 2 ∂intensity a) =
      second a M * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂box S U := by
  let μ := ((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 S)
  let ν := (volume : Measure ℝ).restrict U
  let ρ := (marks a).restrict (Ioc 0 M)
  let A := Ioc 0 S ×ˢ U ×ˢ Ioc 0 M
  have hA : MeasurableSet A := measurableSet_Ioc.prod (hu.prod measurableSet_Ioc)
  have e : box S U = μ.prod ν := (Measure.prod_restrict _ _).symm
  have e' : (intensity a).restrict A = μ.prod (ν.prod ρ) := by
    unfold μ ν ρ
    rw [Measure.prod_restrict U,Measure.prod_restrict]
    rfl
  let g := fun p : Point => ‖p.2.2‖ₑ ^ 2 * ‖f (p.1,p.2.1)‖ₑ ^ 2
  have he : (fun p => ‖markPart S U (Ioc 0 M) (fun _ : Unit => f) ((),p)‖ₑ ^ 2) =
      A.indicator g := by
    funext p
    unfold markPart
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp,indicator_of_mem hp,eNorm_mul,mul_pow]
    rw [indicator_of_notMem hp,indicator_of_notMem hp,eNorm_zero]
    norm_num
  rw [he,lintegral_indicator hA,e,e',← (measurePreserving_prodAssoc μ ν ρ).lintegral_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding g]
  change (∫⁻ z : (ℝ≥0 × ℝ) × ℝ, ‖z.2‖ₑ ^ 2 * ‖f z.1‖ₑ ^ 2 ∂(μ.prod ν).prod ρ) = _
  rw [lintegral_prod _ (by fun_prop),← lintegral_const_mul' _ _ (second_fin hm a)]
  apply lintegral_congr
  intro p
  exact lintegral_mul_const (μ := ρ) (‖f p‖ₑ ^ 2) ((measurable_id (α := ℝ)).eNorm.pow_const (2 : ℕ))

include hu hm in
theorem part_square (a : Index) {f : Ω → ℝ≥0 × ℝ → ℝ} (h : testPred F f)
    (P : Measure Ω) :
    (∫⁻ z, ‖markPart S U (Ioc 0 M) f z‖ₑ ^ 2 ∂P.prod (intensity a)) =
      second a M * ∫⁻ ω, ∫⁻ p, ‖f ω p‖ₑ ^ 2 ∂box S U ∂P := by
  have hv : MarkedPredictable F (markPart S U (Ioc 0 M) f) := part_pred hu measurableSet_Ioc h
  rw [lintegral_prod _ (hv.measurable.eNorm.pow_const (2 : ℕ)).aemeasurable,
    ← lintegral_const_mul' _ _ (second_fin hm a)]
  apply lintegral_congr
  intro ω
  have hf : Measurable (f ω) :=
    (MarkedPredictable.measurable h).comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk
        (measurable_const (a := (0:ℝ))))))
  exact factor_square hu hm a (f ω) hf

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hm in
theorem scalar_second {f : Ω → ℝ≥0 × ℝ → ℝ} (h : testPred F f) (hf : testSquare P S U f)
    (hi : (∫⁻ ω, ∫⁻ p, ‖f ω p‖ₑ ^ 2 ∂box S U ∂P) ≠ ∞) {I : ℝ≥0 → Ω → ℝ}
    (hj : Compensated D (markPart S U (Ioc 0 M) f) I) (T : ℝ≥0) :
    let Q := capMeasure D (upperBand a T hu hb hm)
    (∫⁻ ω, ‖I S ω‖ₑ ^ 2 ∂Q) = second a M * ∫⁻ ω, ∫⁻ p, ‖f ω p‖ₑ ^ 2 ∂box S U ∂Q := by
  intro Q
  let B := upperBand a T hu hb hm
  let v := markPart S U (Ioc 0 M) f
  have hp := hj.predictable
  have hv : MemLp v 2 (P.prod (intensity a)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hp.measurable.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat,part_square hu hm a h]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (second_fin hm a) hi)
  have hs : RetainedOn B v := by
    intro z hz
    exact indicator_of_notMem (show z.2 ∉ Ioc 0 S ×ˢ U ×ˢ Ioc 0 M from
      fun hw => (not_le.mpr hz.2.2) hw.2.2.2) _
  let L := (small_local hu hm h hf a).some
  have he : stopped (fun _ : Ω => (S : WithTop ℝ≥0)) v = v := by
    funext z
    by_cases hmem : z ∈ untilSet (fun _ : Ω => (S : WithTop ℝ≥0))
    · exact indicator_of_mem hmem _
    exact (indicator_of_notMem hmem v).trans (indicator_of_notMem
      (show z.2 ∉ Ioc 0 S ×ˢ U ×ˢ Ioc 0 M from fun e =>
        hmem ⟨e.1.1,WithTop.coe_le_coe.mpr e.1.2⟩) _).symm
  have heq : I S =ᵐ[P] D.predictableIntegral hp hv := by
    refine (hj.isIntegral.localized_eq hp L S).trans ((D.localized_of_square hp L hv S).trans ?_)
    have e := D.process_ae hp hv S
    rw [D.integral_congr _ _ hp hv (EventuallyEq.of_eq he)] at e
    exact e
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  have eq := (hac.ae_eq heq).trans (predictable_switch D B hp hs hv).symm
  rw [← part_square hu hm a h Q]
  have hee : (fun ω => ‖I S ω‖ₑ ^ 2) =ᵐ[Q]
      (fun ω => ‖retainedIntegral D B hp hs (square_switch D B hv) ω‖ₑ ^ 2) :=
    eq.mono fun _ hw => congrArg (fun y : ℝ => ‖y‖ₑ ^ 2) hw
  rw [lintegral_congr_ae hee]
  rw [sq_lintegral (Lp.memLp _).integrable_sq,sq_lintegral (square_switch D B hv).integrable_sq,
    retained_isometry]

end Unified.Theory10
#print axioms Unified.Theory10.scalar_second
