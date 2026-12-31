import Unified.CoupleVarianceBase

/-! The squared difference of the two copies measures the residual
conditional variance. The proof works already in L². -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {N : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

namespace Gap

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma change_law (hy : MeasurePreserving Y Q P) {f : Ω → ℝ} (hm : Measurable f) :
    (∫ z, f (Y z) ∂Q) = ∫ ω, f ω ∂P := by
  rw [← integral_map hy.measurable.aemeasurable hm.aestronglyMeasurable,hy.map_eq]

omit [IsProbabilityMeasure P] in
lemma expand {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, (f ω - g ω)^2 ∂P) =
      (∫ ω, f ω ^ 2 ∂P) + (∫ ω, g ω ^ 2 ∂P) - 2 * ∫ ω, g ω * f ω ∂P := by
  have hi : Integrable (fun ω => g ω * f ω) P := memLp_one_iff_integrable.mp (hg.mul hf)
  simp_rw [show ∀ x y : ℝ, (x-y)^2 = x^2 + y^2 - 2 * (y*x) from fun _ _ => by ring]
  erw [integral_sub (hf.integrable_sq.add hg.integrable_sq) (hi.const_mul 2),
    integral_add hf.integrable_sq hg.integrable_sq,integral_const_mul]

lemma cross (hn : N ≤ m) (hx : MeasurePreserving X Q P) (hy : MeasurePreserving Y Q P)
    (hr : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Q.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | N] ω ∂P)
    {f : Ω → ℝ} (hm : Measurable f) (hf : MemLp f 2 P) :
    (∫ z, f (Y z) * f (X z) ∂Q) = ∫ ω, P[f|N] ω * f ω ∂P := by
  have hg : StronglyMeasurable[m.comap Y] (f ∘ Y) :=
    hm.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  erw [project hy.measurable.comap_le (hf.comp_measurePreserving hx)
    (hf.comp_measurePreserving hy) hg]
  have he := regression hn hx hy hr hm hf
  have hm' : Measurable (P[f|N]) := (stronglyMeasurable_condExp.mono hn).measurable
  refine Eq.trans ?_ (change_law hy (f:=fun ω => P[f|N] ω * f ω) (hm'.mul hm))
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [← hz]
  exact mul_comm _ _

end Gap

theorem variance_gap_L2 (hn : N ≤ m) (hx : MeasurePreserving X Q P) (hy : MeasurePreserving Y Q P)
    (hr : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Q.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | N] ω ∂P)
    {f : Ω → ℝ} (hm : Measurable f) (hf : MemLp f 2 P) :
    (∫ z, (f (X z) - f (Y z))^2 ∂Q) = 2 * ∫ ω, (f ω - P[f|N] ω)^2 ∂P := by
  have he : (∫ ω, P[f|N] ω * f ω ∂P) = ∫ ω, P[f|N] ω ^ 2 ∂P := by
    rw [Gap.project hn hf (hf.condExp one_le_two) stronglyMeasurable_condExp]
    simp only [sq]
  erw [Gap.expand (hf.comp_measurePreserving hx) (hf.comp_measurePreserving hy),
    Gap.expand hf (hf.condExp one_le_two)]
  simp only [Function.comp_apply]
  rw [Gap.cross hn hx hy hr hm hf, Gap.change_law hx (f:=fun ω => f ω ^ 2) (hm.pow_const 2),
    Gap.change_law hy (f:=fun ω => f ω ^ 2) (hm.pow_const 2),he]
  ring

theorem variance_gap (hn : N ≤ m) (hx : MeasurePreserving X Q P) (hy : MeasurePreserving Y Q P)
    (hr : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Q.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | N] ω ∂P)
    (f : Ω → ℝ) (hm : Measurable f) {C : ℝ} (hb : ∀ ω, |f ω| ≤ C) :
    (∫ z, (f (X z) - f (Y z))^2 ∂Q) = 2 * ∫ ω, (f ω - P[f|N] ω)^2 ∂P :=
  variance_gap_L2 hn hx hy hr hm (MemLp.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω))

theorem condVar_gap (hn : N ≤ m) (hx : MeasurePreserving X Q P) (hy : MeasurePreserving Y Q P)
    (hr : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Q.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | N] ω ∂P)
    {f : Ω → ℝ} (hm : Measurable f) (hf : MemLp f 2 P) :
    (∫ z, (f (X z) - f (Y z))^2 ∂Q) = 2 * ∫ ω, condVar N f P ω ∂P := by
  rw [variance_gap_L2 hn hx hy hr hm hf,condVar,integral_condExp hn]
  rfl

theorem mass_gap (hn : N ≤ m) (hx : MeasurePreserving X Q P) (hy : MeasurePreserving Y Q P)
    (hr : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Q.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | N] ω ∂P)
    (M : Ω → ℝ) (hm : Measurable M)
    (hpos : 0 < ∫ ω, (Real.arctan (M ω) - P[(fun ω => Real.arctan (M ω))|N] ω)^2 ∂P) :
    0 < Q {z | M (X z) ≠ M (Y z)} := by
  let f := fun ω => Real.arctan (M ω)
  have hb (ω) : |f ω| ≤ Real.pi / 2 := abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  have he := variance_gap hn hx hy hr f (Real.continuous_arctan.measurable.comp hm) hb
  have hp := (mul_pos (by norm_num : (0:ℝ)<2) hpos).trans_eq he.symm
  by_contra! hzero
  have hae : ∀ᵐ z ∂Q, M (X z) = M (Y z) := ae_iff.mpr (nonpos_iff_eq_zero.mp hzero)
  apply hp.ne'
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with z hz
  simp [f,hz]

end Unified.Couple
#print axioms Unified.Couple.variance_gap
#print axioms Unified.Couple.condVar_gap
#print axioms Unified.Couple.mass_gap
