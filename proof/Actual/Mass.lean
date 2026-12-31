import Actual.Primitive
open MeasureTheory Set Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter
open scoped NNReal ENNReal Topology CompactlySupported BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {v u : Paths.Field Ω} {a : ℝ} {H : ℝ≥0 → Test → Ω → ℝ}

def Y (μ : FiniteMeasure ℝ) (v : Paths.Field Ω) (H : ℝ≥0 → Test → Ω → ℝ)
    (ω : Ω) (f : C_c(ℝ,ℝ)) (t : ℝ≥0) :=
  (∫ x, f x ∂μ) + 1/2 * flowPair v (deriv (deriv f)) ω t +
    H t (flat f.toBoundedContinuousFunction) ω

def total (μ : FiniteMeasure ℝ) (H : ℝ≥0 → Test → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :=
  μ.toMeasure.real univ + H t (flat 1) ω

theorem cutoff_prob (μ : FiniteMeasure ℝ)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) (h : Realized P F a u H) :
    UniformProb P (fun n ω => Y μ v H ω (cutoff n)) (total μ H) := by
  intro T ε he
  have he' := half_pos he
  obtain ⟨L,hL,hbound⟩ := Clock.test_second_bound
  let D (n : ℕ) (ω : Ω) := |(∫ x, cutoff n x ∂μ) - μ.toMeasure.real univ| +
    1/2 * ((∫ p, ‖height v ω p‖ ∂horizon T) * (L / ((n:ℝ)+1)^2))
  have hm (n) : AEStronglyMeasurable (D n) P := by
    have h' : Measurable (fun ω => ∫ p, ‖height v ω p‖ ∂horizon T) :=
      ((height_meas hv).norm.stronglyMeasurable.integral_prod_right' (ν:=horizon T)).measurable
    exact (measurable_const.add (measurable_const.mul (h'.mul measurable_const))).aestronglyMeasurable
  have hd (ω) : Tendsto (fun n => D n ω) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hr := tendsto_const_nhds.div_atTop (a:=L) ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp ht)
    simpa [D] using (((cutoff_initial μ).sub_const (μ.toMeasure.real univ)).abs.add
      ((hr.const_mul (∫ p, ‖height v ω p‖ ∂horizon T)).const_mul (1/2:ℝ)))
  have hd' := tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_of_tendsto_ae (g:=fun _ => 0) hm (ae_of_all _ hd)) _ he'
  simp only [sub_zero,Real.norm_eq_abs] at hd'
  have hsum := hd'.add (realized_cutoffs h T he')
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun n => le_trans (measure_mono_ae ?_) (measure_union_le ..))
  filter_upwards [height_int hv hl] with ω hw
  rintro ⟨t,ht,hlarge⟩
  have hle : horizon t ≤ horizon T :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right (show (t:ℝ) ≤ T from ht)) le_rfl) le_rfl
  have hcost : ‖flowPair v (deriv (deriv (cutoff n))) ω t‖ ≤
      (∫ p, ‖height v ω p‖ ∂horizon T) * (L / ((n:ℝ)+1)^2) := by
    rw [flowPair,← integral_mul_const]
    apply (norm_integral_le_integral_norm _).trans
    apply le_trans _ (integral_mono_measure hle
      (ae_of_all _ fun p => mul_nonneg (norm_nonneg _) (by positivity)) ((hw T).norm.mul_const _))
    exact integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg _)
      (((hw T).norm.mul_const _).mono_measure hle) (ae_of_all _ fun p => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound n p.2) (norm_nonneg _))
  have hdist : dist (Y μ v H ω (cutoff n) t) (total μ H ω t) ≤
      D n ω + |H t (spatialCut n) ω - H t (flat 1) ω| := by
    rw [Real.dist_eq,Y,total,show ∀ a b c d e : ℝ, a+b+c-(d+e)=a-d+b+(c-e) by intros; ring]
    apply (abs_add_le _ _).trans
    apply add_le_add _ le_rfl
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost (by norm_num))
  by_cases ha : ε/2 ≤ |D n ω|
  · exact Or.inl ha
  exact Or.inr ⟨t,ht,by linarith [hlarge.trans hdist,le_abs_self (D n ω)]⟩

end SHEClosed.Actual
