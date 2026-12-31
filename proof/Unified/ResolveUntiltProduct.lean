import Unified.ResolveUntiltMeas

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Unified.Resolve.Untilt

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a j r : ℝ} {ξ : Ω → State} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {s t : ℝ≥0} {f : Probe}

def factor (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ) (s : ℝ≥0) (ω : Ω) :=
  exp (charge u a j f r s ω) * price u a j f r s ω

def aux (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ)
    (t : ℝ≥0) (s : ℝ) (ω : Ω) :=
  factor u a j f r s.toNNReal ω * tilt X u a j f r t ω

abbrev PriceInt (P : Measure Ω) (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (r : ℝ) (t : ℝ≥0) :=
  Integrable (Function.uncurry (fun s : ℝ => price u a j f r s.toNNReal))
    ((volume.restrict (Ioc (0:ℝ) (t:ℝ))).prod P)

omit m in
theorem aux_bound (X : Paths.Process Ω) {ω : Ω} (hst : s ≤ t)
    (hw : IntegrableOn (fun v : ℝ => price u a j f r v.toNNReal ω) (Ioc (0:ℝ) (t:ℝ))) :
    ‖factor u a j f r s ω * tilt X u a j f r t ω‖ ≤ price u a j f r s ω := by
  have hc : charge u a j f r s ω ≤ charge u a j f r t ω :=
    setIntegral_mono_set hw (ae_of_all _ fun v => price_nonneg ..)
      (ae_of_all _ fun _ hv => Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst) hv)
  have hp := price_nonneg u a j f r s ω
  have he := exp_le_one_iff.mpr (sub_nonpos.mpr hc)
  rw [factor,Real.norm_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le hp) (tilt_nonneg ..)),
    tilt,show ∀ v p b c : ℝ, exp v * p * (b * exp (-c)) = p * (b * exp (v-c))
      from fun v p b c => by rw [sub_eq_add_neg,exp_add]; ring]
  exact mul_le_of_le_one_right hp ((mul_le_of_le_one_right ((f.flow _).positive _) he).trans
    ((f.flow _).bound _))

theorem aux_int (h : Shift.RandomPaths P F a ξ X u) (hb : PriceInt P u a j f r t) :
    Integrable (Function.uncurry (aux X u a j f r t))
      ((volume.restrict (Ioc (0:ℝ) (t:ℝ))).prod P) := by
  have hm : Measurable (Function.uncurry (aux X u a j f r t)) :=
    ((charge_meas h.predictable a j f r).exp.mul
      ((price_meas h.predictable a j f r).comp (measurable_fst.real_toNNReal.prodMk
        measurable_snd))).mul
          (((tilt_adapted h j f r t).mono (F.le t) le_rfl).comp measurable_snd)
  apply Integrable.mono hb hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb.prod_left_ae,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hw hz
  exact (aux_bound X (Real.toNNReal_le_iff_le_coe.mpr hz.2) hw).trans
    (by rw [Real.norm_eq_abs]; exact le_abs_self _)

omit m in
theorem aux_primitive (X : Paths.Process Ω) {ω : Ω}
    (hw : IntegrableOn (fun v : ℝ => price u a j f r v.toNNReal ω) (Ioc (0:ℝ) (t:ℝ))) :
    (f.flow (r-t)).test (X t ω) = tilt X u a j f r t ω +
      ∫ v in Ioc (0:ℝ) (t:ℝ), aux X u a j f r t v ω := by
  have he : (∫ v in Ioc (0:ℝ) (t:ℝ), factor u a j f r v.toNNReal ω) =
      exp (charge u a j f r t ω) - 1 := by
    refine Eq.trans ?_ (exp_primitive t.coe_nonneg (fun _ => price_nonneg ..) hw)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    simp only [factor,charge,Real.coe_toNNReal _ hv.1.le]
  unfold aux
  rw [integral_mul_const,he,tilt,exp_neg]
  field_simp
  ring

theorem aux_cond (he : TiltEquation P F X u a j) (h : Shift.RandomPaths P F a ξ X u)
    (hst : s ≤ t) (ht : (t:ℝ) < r)
    (hi : Integrable (factor u a j f r s * tilt X u a j f r t) P) :
    (∫ ω, factor u a j f r s ω * tilt X u a j f r t ω ∂P) =
      ∫ ω, (f.flow (r-s)).test (X s ω) * price u a j f r s ω ∂P := by
  have hcond : P[tilt X u a j f r t | F s] =ᵐ[P] tilt X u a j f r s :=
    (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (tilt_int h j f r t)
      (fun _ _ _ => (tilt_int h j f r s).integrableOn)
      (fun A hA _ => (he f r s t hst ht A hA).symm)
      (tilt_adapted h j f r s).aestronglyMeasurable).symm
  have hm : Measurable[F s] (factor u a j f r s) :=
    (charge_adapted h.predictable a j f r s).exp.mul (price_adapted h.predictable a j f r s)
  have hd := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hi (tilt_int h j f r t)
  change (∫ ω, (factor u a j f r s * tilt X u a j f r t) ω ∂P) = _
  rw [← integral_condExp (F.le s)]
  apply integral_congr_ae
  filter_upwards [hd,hcond] with ω hw hw'
  rw [hw,Pi.mul_apply,hw',factor,tilt,exp_neg]
  field_simp

end Unified.Resolve.Untilt
