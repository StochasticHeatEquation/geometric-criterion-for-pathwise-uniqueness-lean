import Unified.Local20.WindowCoeff

/-! No extra moment hypothesis on the clipped residual. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window

theorem weight_int : Integrable weight slab := by
  refine (integrable_prod_iff measurable_weight.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [weight,zero_sub,heatKernel_neg] using!
      integrable_heatKernel_sub (show 0 < 4-2*t by linarith [ht.2]) 0
  · refine (integrable_const (1:ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h : 0 < 4-2*t := by linarith [ht.2]
    simpa only [weight,Real.norm_of_nonneg (heatKernel_nonneg _ _),zero_sub,heatKernel_neg]
      using (integral_heatKernel_sub h 0).symm

theorem weight_finite {a : ℝ} (ha : 1 < a) : eLpNorm' weight a slab < ∞ := by
  have ha' := zero_lt_one.trans ha
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  refine (lt_of_le_of_lt (lintegral_mono_ae ?_) weight_int.hasFiniteIntegral).ne
  filter_upwards [slab_time_ae] with y hy
  have hw : ‖weight y‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (weight_unit hy.2)
  exact (ENNReal.rpow_le_rpow_of_exponent_ge hw ha.le).trans_eq (ENNReal.rpow_one _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {u v : Paths.Field Ω}
variable {X U V : Ω → Field} {a γ B : ℝ}
theorem norm_meas (a : ℝ) (p : Tail.Pred F (readField X)) :
    Measurable (normAt a X) := by
  let g := fun q : Ω × ℝ × ℝ => weight q.2 * readField X q.2.1.toNNReal q.1 q.2.2
  have hg : Measurable g := (measurable_weight.comp measurable_snd).mul p.meas
  have hm := ((hg.eNorm.pow_const a).lintegral_prod_right' (ν := slab)).pow_const
    ((1:ℝ)/a)
  convert hm.ennreal_toReal using 1
  funext ω
  symm
  unfold normAt wNorm eLpNorm'
  apply congrArg ENNReal.toReal
  apply congrArg (fun x : ℝ≥0∞ => x ^ ((1:ℝ)/a))
  apply lintegral_congr_ae
  filter_upwards [slab_time_ae] with q hq
  simp only [g,readField,Real.coe_toNNReal _ hq.1,Prod.mk.eta]
  rfl

theorem rem_finite [IsProbabilityMeasure P] (p : Tail.Pred F (readField U))
    (q : Tail.Pred F (readField V)) (hu : ∀ ω, Measurable (U ω)) (hv : ∀ ω, Measurable (V ω))
    (nu : ∀ ω p, 0 ≤ U ω p) (nv : ∀ ω p, 0 ≤ V ω p)
    (ha : 1 < a) (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < B) :
    FiniteWeighted P a (rem γ B U V) := by
  let C := (B ^ (-1/(1-γ))) ^ γ
  have hc : 0 ≤ C := by unfold C; positivity
  have hi : eLpNorm' (C • weight) a slab < ∞ := by
    rw [eLpNorm'_const_smul _ (zero_lt_one.trans ha)]
    exact ENNReal.mul_lt_top (by finiteness) (weight_finite ha)
  have hm (ω) : Measurable (rem γ B U V ω) := by
    have hm' : Measurable (coeff γ B U V ω) :=
      measurable_const.min ((((hu ω).pow_const γ).sub ((hv ω).pow_const γ)).div
        ((hu ω).sub (hv ω)))
    exact (((hu ω).pow_const γ).sub ((hv ω).pow_const γ)).sub (hm'.mul ((hu ω).sub (hv ω)))
  have hle (ω) : eLpNorm' (weight • rem γ B U V ω) a slab ≤ eLpNorm' (C • weight) a slab := by
    refine eLpNorm'_mono_ae (zero_lt_one.trans ha).le (ae_of_all _ fun y => ?_)
    change ‖weight y * rem γ B U V ω y‖ ≤ ‖C * weight y‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg hc,mul_comm C]
    exact mul_le_mul_of_nonneg_left (rem_bound nu nv hg hg' hb _ _) (norm_nonneg _)
  have hp : Tail.Pred F (readField (rem γ B U V)) :=
    pred_sub (power_pred p q γ) (linear_pred (coeff_pred p q γ B) (pred_sub p q))
  refine ⟨ae_of_all _ hm,ae_of_all _ fun ω => (lt_of_le_of_lt (hle ω) hi).ne,?_⟩
  refine (integrable_const (eLpNorm' (C • weight) a slab).toReal).mono'
    (norm_meas a hp).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ normAt a (rem γ B U V) ω from wNorm_nonneg _ _)]
  exact ENNReal.toReal_mono hi.ne (hle ω)

end Unified.Local20.Window

#check Unified.Local20.Window.rem_finite
#print axioms Unified.Local20.Window.weight_finite
#print axioms Unified.Local20.Window.rem_finite
