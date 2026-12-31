import Unified.Local18.WindowLaplace

/- The true density of a difference process must not be identified with
   the field in its jump or Gaussian price. Generalize the past-event
   argument in ResolveUntiltProduct, Local18.TiltPast and TiltRate by
   using only predictability for the price field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup Unified.Local18
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.ExcessTilt
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {p : Parameters} {l : ℝ} {a j r : ℝ} {s t : ℝ≥0} {f : Probe} {ξ : Ω → FM} {B : Set Ω}

structure PairedPaths (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ)
    (ξ : Ω → FM) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  carrier : ∃ v, RandomPaths P F α ξ X v
  predictable : Paths.PredictableField F.predictable u

omit [IsProbabilityMeasure P] in
theorem PairedPaths.adapted (h : PairedPaths P F a ξ X u) : Adapted F X :=
  h.carrier.choose_spec.adapted

omit [IsProbabilityMeasure P] in
theorem PairedPaths.cadlag (h : PairedPaths P F a ξ X u) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := h.carrier.choose_spec.cadlag

structure Data (p : Parameters) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (ξ : Ω → FM) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : PairedPaths P F p.a ξ X u
  tilt : TiltEquation P F X u p.a p.j
  spatial : ∀ (f : Probe) {r : ℝ} {t : ℝ≥0}, (t:ℝ) < r →
    Integrable (fun z : (ℝ × Ω) × ℝ =>
      (f.flow (r-(z.1.1.toNNReal:ℝ))).f z.2 ^ p.a *
        (u z.1.1.toNNReal z.1.2 z.2 : ℝ)^p.j) ((joint P t).prod volume)

omit [IsProbabilityMeasure P] in
theorem price_int (h : Data p P F ξ X u) (f : Probe) (ht : (t:ℝ) < r) :
    PriceInt P u p.a p.j f r t :=
  (h.spatial f ht).integral_prod_left

omit [IsProbabilityMeasure P] in
theorem ex_tilt_adapted (h : PairedPaths P F a ξ X u) (j : ℝ) (f : Probe) (r : ℝ) :
    Adapted F (tilt X u a j f r) := fun t =>
  ((f.flow (r-t)).measurable.comp (h.adapted t)).mul (charge_adapted h.predictable a j f r t).neg.exp

theorem ex_tilt_int (h : PairedPaths P F a ξ X u) (j : ℝ) (f : Probe) (r : ℝ) (t : ℝ≥0) :
    Integrable (tilt X u a j f r t) P :=
  Integrable.of_bound (((ex_tilt_adapted h j f r t).mono (F.le t) le_rfl).aestronglyMeasurable)
    1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (tilt_nonneg ..)]
      exact tilt_bound ..)

theorem ex_aux_int (h : PairedPaths P F a ξ X u) (hb : PriceInt P u a j f r t) :
    Integrable (Function.uncurry (aux X u a j f r t))
      ((volume.restrict (Ioc (0:ℝ) (t:ℝ))).prod P) := by
  have hm : Measurable (Function.uncurry (aux X u a j f r t)) :=
    ((charge_meas h.predictable a j f r).exp.mul
      ((price_meas h.predictable a j f r).comp (measurable_fst.real_toNNReal.prodMk
        measurable_snd))).mul
          (((ex_tilt_adapted h j f r t).mono (F.le t) le_rfl).comp measurable_snd)
  apply Integrable.mono hb hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb.prod_left_ae,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hw hz
  exact (aux_bound X (Real.toNNReal_le_iff_le_coe.mpr hz.2) hw).trans
    (by rw [Real.norm_eq_abs]; exact le_abs_self _)

theorem ex_tilt_past_mul (he : TiltEquation P F X u a j) (h : PairedPaths P F a ξ X u)
    (hst : s ≤ t) (ht : (t:ℝ) < r) (hb : MeasurableSet[F s] B)
    {w : Ω → ℝ} (mw : Measurable[F s] w) (hi : Integrable (w * tilt X u a j f r t) P) :
    (∫ ω in B, w ω * tilt X u a j f r t ω ∂P) =
      ∫ ω in B, w ω * tilt X u a j f r s ω ∂P := by
  have hc : P[tilt X u a j f r t | F s] =ᵐ[P] tilt X u a j f r s :=
    (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (ex_tilt_int h j f r t)
      (fun _ _ _ => (ex_tilt_int h j f r s).integrableOn)
      (fun A hA _ => (he f r s t hst ht A hA).symm)
      (ex_tilt_adapted h j f r s).aestronglyMeasurable).symm
  have hd := condExp_mul_of_stronglyMeasurable_left mw.stronglyMeasurable hi (ex_tilt_int h j f r t)
  change (∫ ω in B, (w * tilt X u a j f r t) ω ∂P) = _
  rw [← setIntegral_condExp (F.le s) hi hb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_of_ae hc] with ω eq eq'
  rw [eq,Pi.mul_apply,eq']

theorem ex_aux_read (h : PairedPaths P F a ξ X u) (hi : PriceInt P u a j f r t) (B : Set Ω) :
    IntegrableOn (auxRead P X u a j f r t B) (Ioc 0 (t:ℝ)) ∧
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, tilt X u a j f r t ω ∂P) +
        ∫ v in Ioc 0 (t:ℝ), auxRead P X u a j f r t B v := by
  have ha := (ex_aux_int h hi).mono_measure (Measure.prod_mono le_rfl
    (show P.restrict B ≤ P from Measure.restrict_le_self))
  have e : (fun ω => (f.flow (r-t)).test (X t ω)) =ᵐ[P.restrict B]
      fun ω => tilt X u a j f r t ω + ∫ v in Ioc 0 (t:ℝ), aux X u a j f r t v ω := by
    filter_upwards [ae_restrict_of_ae hi.prod_left_ae] with ω hw
    exact aux_primitive X hw
  refine ⟨ha.integral_prod_left,?_⟩
  unfold auxRead
  rw [integral_congr_ae e,integral_integral_swap ha]
  exact integral_add (ex_tilt_int h j f r t).integrableOn ha.integral_prod_right

theorem ex_event_balance (he : TiltEquation P F X u a j) (h : PairedPaths P F a ξ X u)
    (hi : PriceInt P u a j f r t) (hst : s ≤ t) (ht : (t:ℝ) < r)
    (hb : MeasurableSet[F s] B) :
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, (f.flow (r-s)).test (X s ω) ∂P) +
      ∫ v in Ioc (s:ℝ) (t:ℝ), ∫ ω in B, obsRate X u a j f r v ω ∂P := by
  have hs : Ioc (0:ℝ) (s:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst)
  have hi' : PriceInt P u a j f r s :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
  obtain ⟨ia,ea⟩ := ex_aux_read h hi B
  obtain ⟨_,eb⟩ := ex_aux_read h hi' B
  have hi₀ := (ex_aux_int h hi).prod_right_ae
  have mf (v : ℝ) : Measurable[F v.toNNReal] (factor u a j f r v.toNNReal) :=
    (charge_adapted h.predictable a j f r _).exp.mul (price_adapted h.predictable a j f r _)
  have eq₁ : (∫ v in Ioc 0 (s:ℝ), auxRead P X u a j f r t B v) =
      ∫ v in Ioc 0 (s:ℝ), auxRead P X u a j f r s B v := by
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hi₀,
      ae_restrict_mem measurableSet_Ioc] with v hv hvs
    exact ex_tilt_past_mul he h hst ht hb ((mf v).mono
      (F.mono (Real.toNNReal_le_iff_le_coe.mpr hvs.2)) le_rfl) hv
  have hd : Ioc (0:ℝ) (t:ℝ) \ Ioc 0 (s:ℝ) = Ioc (s:ℝ) (t:ℝ) := by
    ext v
    simp only [mem_Ioc,Set.mem_sdiff]
    have := s.coe_nonneg
    grind
  have sub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_left s.coe_nonneg
  have eq₂ : (∫ v in Ioc (s:ℝ) (t:ℝ), auxRead P X u a j f r t B v) =
      ∫ v in Ioc (s:ℝ) (t:ℝ), ∫ ω in B, obsRate X u a j f r v ω ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) hi₀,
      ae_restrict_mem measurableSet_Ioc] with v hv hvs
    have vs : s ≤ v.toNNReal := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (sub hvs).1.le]
      exact hvs.1.le
    have vt := Real.toNNReal_le_iff_le_coe.mpr hvs.2
    refine (ex_tilt_past_mul he h vt ht (F.mono vs _ hb) (mf v) hv).trans ?_
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Untilt.factor,tilt,obsRate,Real.coe_toNNReal _ (sub hvs).1.le,Real.exp_neg]
    field_simp
  have ed := setIntegral_sdiff measurableSet_Ioc ia hs
  rw [hd,eq₁,eq₂] at ed
  rw [ea,eb,he f r s t hst ht B hb,ed]
  ring

omit [IsProbabilityMeasure P] in
theorem ex_obs_integrable (h : PairedPaths P F a ξ X u) (hi : PriceInt P u a j f r t) :
    Integrable (Function.uncurry (obsRate X u a j f r)) (joint P t) := by
  have hme := (f.flow_test_meas.comp (((measurable_const (a := r)).sub measurable_fst).prodMk
    (meas_read h.carrier.choose_spec))).mul ((price_meas h.predictable a j f r).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd))
  have m : AEStronglyMeasurable (Function.uncurry (obsRate X u a j f r)) (joint P t) := by
    refine hme.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (version_spec h.carrier.choose_spec).2] with z hz
    dsimp only [Function.uncurry,Function.comp_apply,obsRate,Occup.read]
    rw [hz]
    rfl
  refine hi.mono' m ?_
  filter_upwards with z
  change ‖obsRate X u a j f r z.1 z.2‖ ≤ _
  rw [Real.norm_of_nonneg (obs_nonneg ..)]
  exact mul_le_of_le_one_left (price_nonneg ..) ((f.flow _).bound _)

theorem ex_drift_balance (he : TiltEquation P F X u a j) (h : PairedPaths P F a ξ X u)
    (hi : PriceInt P u a j f r t) (hst : s ≤ t) (ht : (t:ℝ) < r)
    (hb : MeasurableSet[F s] B) :
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, (f.flow (r-s)).test (X s ω) ∂P) +
      ∫ ω in B, (∫ v in Ioc (s:ℝ) (t:ℝ), obsRate X u a j f r v ω) ∂P := by
  have sub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_left s.coe_nonneg
  have hx := (ex_obs_integrable h hi).mono_measure (Measure.prod_mono
    (Measure.restrict_mono sub le_rfl) (show P.restrict B ≤ P from Measure.restrict_le_self))
  rw [ex_event_balance he h hi hst ht hb,integral_integral_swap hx]

end SHEUnified.Group12.ExcessTilt
end

#print axioms SHEUnified.Group12.ExcessTilt.ex_drift_balance
