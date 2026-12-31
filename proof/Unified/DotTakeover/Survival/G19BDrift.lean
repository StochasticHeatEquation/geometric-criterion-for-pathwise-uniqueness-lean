import Unified.DotTakeover.Survival.G19BFlow

open MeasureTheory ProbabilityTheory SheTheorem Unified Unified.Shift Unified.Resolve
open Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

open Unified.Local18 Unified.Resolve.Occup Unified.Resolve.Untilt
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u z : Paths.Field Ω}
    {a j r : ℝ} {s t : ℝ≥0} {f : Probe} {ξ : Ω → FM} {B : Set Ω}

/-- Unlike RandomPaths X u, the variable z represents X and u prices its noise.
    These may be distinct. -/
structure Layer (P : Measure Ω) (F : Filtration ℝ≥0 m) (a : ℝ)
    (ξ : Ω → FM) (X : Paths.Process Ω) (z u : Paths.Field Ω) : Prop where
  raw : RandomPaths P F a ξ X z
  predictable : Paths.PredictableField F.predictable u

-- Adapted from ResolveUntiltMeas, ResolveUntiltProduct and Local18.TiltPast.
-- Tests use raw.adapted. Every price and every charge uses only predictable.
omit [IsProbabilityMeasure P] in
theorem layer_tilt_adapted (h : Layer P F a ξ X z u) (j : ℝ) (f : Probe) (r : ℝ) :
    Adapted F (tilt X u a j f r) := fun t =>
  ((f.flow (r-t)).measurable.comp (h.raw.adapted t)).mul (charge_adapted h.predictable a j f r t).neg.exp

theorem layer_tilt_int (h : Layer P F a ξ X z u) (j : ℝ) (f : Probe) (r : ℝ) (t : ℝ≥0) :
    Integrable (tilt X u a j f r t) P :=
  Integrable.of_bound (((layer_tilt_adapted h j f r t).mono (F.le t) le_rfl).aestronglyMeasurable)
    1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (tilt_nonneg ..)]
      exact tilt_bound ..)

theorem layer_aux_int (h : Layer P F a ξ X z u) (hb : PriceInt P u a j f r t) :
    Integrable (Function.uncurry (aux X u a j f r t))
      ((volume.restrict (Ioc (0:ℝ) (t:ℝ))).prod P) := by
  have hm : Measurable (Function.uncurry (aux X u a j f r t)) :=
    ((charge_meas h.predictable a j f r).exp.mul
      ((price_meas h.predictable a j f r).comp (measurable_fst.real_toNNReal.prodMk
        measurable_snd))).mul
          (((layer_tilt_adapted h j f r t).mono (F.le t) le_rfl).comp measurable_snd)
  apply Integrable.mono hb hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb.prod_left_ae,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hw hz
  exact (aux_bound X (Real.toNNReal_le_iff_le_coe.mpr hz.2) hw).trans
    (by rw [Real.norm_eq_abs]; exact le_abs_self _)

theorem layer_tilt_past_mul (he : TiltEquation P F X u a j) (h : Layer P F a ξ X z u)
    (hst : s ≤ t) (ht : (t:ℝ) < r) (hb : MeasurableSet[F s] B)
    {w : Ω → ℝ} (mw : Measurable[F s] w) (hi : Integrable (w * tilt X u a j f r t) P) :
    (∫ ω in B, w ω * tilt X u a j f r t ω ∂P) =
      ∫ ω in B, w ω * tilt X u a j f r s ω ∂P := by
  have hc : P[tilt X u a j f r t | F s] =ᵐ[P] tilt X u a j f r s :=
    (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (layer_tilt_int h j f r t)
      (fun _ _ _ => (layer_tilt_int h j f r s).integrableOn)
      (fun A hA _ => (he f r s t hst ht A hA).symm)
      (layer_tilt_adapted h j f r s).aestronglyMeasurable).symm
  have hd := condExp_mul_of_stronglyMeasurable_left mw.stronglyMeasurable hi (layer_tilt_int h j f r t)
  change (∫ ω in B, (w * tilt X u a j f r t) ω ∂P) = _
  rw [← setIntegral_condExp (F.le s) hi hb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_of_ae hc] with ω eq eq'
  rw [eq,Pi.mul_apply,eq']

theorem layer_aux_read (h : Layer P F a ξ X z u) (hi : PriceInt P u a j f r t) (B : Set Ω) :
    IntegrableOn (auxRead P X u a j f r t B) (Ioc 0 (t:ℝ)) ∧
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, tilt X u a j f r t ω ∂P) +
        ∫ v in Ioc 0 (t:ℝ), auxRead P X u a j f r t B v := by
  have ha := (layer_aux_int h hi).mono_measure (Measure.prod_mono le_rfl
    (show P.restrict B ≤ P from Measure.restrict_le_self))
  have e : (fun ω => (f.flow (r-t)).test (X t ω)) =ᵐ[P.restrict B]
      fun ω => tilt X u a j f r t ω + ∫ v in Ioc 0 (t:ℝ), aux X u a j f r t v ω := by
    filter_upwards [ae_restrict_of_ae hi.prod_left_ae] with ω hw
    exact aux_primitive X hw
  refine ⟨ha.integral_prod_left,?_⟩
  unfold auxRead
  rw [integral_congr_ae e,integral_integral_swap ha]
  exact integral_add (layer_tilt_int h j f r t).integrableOn ha.integral_prod_right

theorem layer_event_balance (he : TiltEquation P F X u a j) (h : Layer P F a ξ X z u)
    (hi : PriceInt P u a j f r t) (hst : s ≤ t) (ht : (t:ℝ) < r)
    (hb : MeasurableSet[F s] B) :
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, (f.flow (r-s)).test (X s ω) ∂P) +
      ∫ v in Ioc (s:ℝ) (t:ℝ), ∫ ω in B, obsRate X u a j f r v ω ∂P := by
  have hs : Ioc (0:ℝ) (s:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst)
  have hi' : PriceInt P u a j f r s :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
  obtain ⟨ia,ea⟩ := layer_aux_read h hi B
  obtain ⟨_,eb⟩ := layer_aux_read h hi' B
  have hi₀ := (layer_aux_int h hi).prod_right_ae
  have mf (v : ℝ) : Measurable[F v.toNNReal] (factor u a j f r v.toNNReal) :=
    (charge_adapted h.predictable a j f r _).exp.mul (price_adapted h.predictable a j f r _)
  have eq₁ : (∫ v in Ioc 0 (s:ℝ), auxRead P X u a j f r t B v) =
      ∫ v in Ioc 0 (s:ℝ), auxRead P X u a j f r s B v := by
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hi₀,
      ae_restrict_mem measurableSet_Ioc] with v hv hvs
    exact layer_tilt_past_mul he h hst ht hb ((mf v).mono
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
    refine (layer_tilt_past_mul he h vt ht (F.mono vs _ hb) (mf v) hv).trans ?_
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Untilt.factor,tilt,obsRate,Real.coe_toNNReal _ (sub hvs).1.le,Real.exp_neg]
    field_simp
  have ed := setIntegral_sdiff measurableSet_Ioc ia hs
  rw [hd,eq₁,eq₂] at ed
  rw [ea,eb,he f r s t hst ht B hb,ed]
  ring


omit [IsProbabilityMeasure P] in
theorem layer_obs_integrable (h : Layer P F a ξ X z u) (hi : PriceInt P u a j f r t) :
    Integrable (Function.uncurry (obsRate X u a j f r)) (joint P t) := by
  have hme := (f.flow_test_meas.comp (((measurable_const (a := r)).sub measurable_fst).prodMk
    (meas_read h.raw))).mul ((price_meas h.predictable a j f r).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd))
  have m : AEStronglyMeasurable (Function.uncurry (obsRate X u a j f r)) (joint P t) := by
    refine hme.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (version_spec h.raw).2] with z hz
    dsimp only [Function.uncurry,Function.comp_apply,obsRate,Occup.read]
    rw [hz]
    rfl
  refine hi.mono' m ?_
  filter_upwards with z
  change ‖obsRate X u a j f r z.1 z.2‖ ≤ _
  rw [Real.norm_of_nonneg (obs_nonneg ..)]
  exact mul_le_of_le_one_left (price_nonneg ..) ((f.flow _).bound _)

theorem layer_drift_balance (he : TiltEquation P F X u a j) (h : Layer P F a ξ X z u)
    (hi : PriceInt P u a j f r t) (hst : s ≤ t) (ht : (t:ℝ) < r)
    (hb : MeasurableSet[F s] B) :
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, (f.flow (r-s)).test (X s ω) ∂P) +
      ∫ ω in B, (∫ v in Ioc (s:ℝ) (t:ℝ), obsRate X u a j f r v ω) ∂P := by
  have sub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_left s.coe_nonneg
  have hx := (layer_obs_integrable h hi).mono_measure (Measure.prod_mono
    (Measure.restrict_mono sub le_rfl) (show P.restrict B ≤ P from Measure.restrict_le_self))
  rw [layer_event_balance he h hi hst ht hb,integral_integral_swap hx]


variable [F.IsComplete P]
omit [IsProbabilityMeasure P] in
theorem layer_obs_adapted {α : ℝ} (h : Layer P F α (fun _ => μ) X z u)
    (j : ℝ) (f : Probe) (r : ℝ) (w v : ℝ≥0) :
    Measurable[F v] (fun ω => ∫ s in Ioc (w:ℝ) (v:ℝ), obsRate X u α j f r s ω) := by
  classical
  let G := {ω | IsCadlag (fun t => X t ω)}
  have mg : MeasurableSet[F v] G := (Filtration.IsComplete.measurableSet_of_null
    (μ := P) (show P Gᶜ = 0 from mem_ae_iff.mp h.raw.cadlag) v).of_compl
  let K (t : ℝ≥0) := G.indicator (fun ω => (f.flow (r-min v t)).test (X (min v t) ω))
  have hm (t) : Measurable[F v] (K t) :=
    (((f.flow _).measurable.comp (h.raw.adapted _)).mono (F.mono (min_le_left ..)) le_rfl).indicator mg
  have hc (ω) : IsRightContinuous (fun t => K t ω) := by
    by_cases hw : ω ∈ G
    · simp only [K,indicator_of_mem hw]
      exact (Tail.cadlag_min (flow_cadlag f r hw) v).isRightContinuous
    simp only [K,indicator_of_notMem hw]
    exact continuous_const.isCadlag.isRightContinuous
  let J (z : Ω × ℝ) := K z.2.toNNReal z.1 * price u α j f r (min z.2.toNNReal v) z.1
  have mv : Measurable[F v] (fun ω => ∫ s in Ioc (w:ℝ) (v:ℝ), J (ω,s)) := by
    exact @rate_primitive_meas Ω (F v) K _ hm hc (price_min h.predictable α j f r v) w v
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (mv hS)
  filter_upwards [h.raw.cadlag] with ω hw
  have e : (∫ s in Ioc (w:ℝ) (v:ℝ), J (ω,s)) =
      ∫ s in Ioc (w:ℝ) (v:ℝ), obsRate X u α j f r s ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have le := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp only [J,K,indicator_of_mem (show ω ∈ G from hw),min_eq_right le,min_eq_left le,
      Real.coe_toNNReal s (w.coe_nonneg.trans hs.1.le),obsRate]
  simp only [mem_preimage,e]


end SHEUnified.Group19
end

#check @SHEUnified.Group19.Layer
#print axioms SHEUnified.Group19.Layer
#check @SHEUnified.Group19.layer_tilt_adapted
#print axioms SHEUnified.Group19.layer_tilt_adapted
#check @SHEUnified.Group19.layer_tilt_int
#print axioms SHEUnified.Group19.layer_tilt_int
#check @SHEUnified.Group19.layer_aux_int
#print axioms SHEUnified.Group19.layer_aux_int
#check @SHEUnified.Group19.layer_tilt_past_mul
#print axioms SHEUnified.Group19.layer_tilt_past_mul
#check @SHEUnified.Group19.layer_aux_read
#print axioms SHEUnified.Group19.layer_aux_read
#check @SHEUnified.Group19.layer_event_balance
#print axioms SHEUnified.Group19.layer_event_balance
#check @SHEUnified.Group19.layer_obs_integrable
#print axioms SHEUnified.Group19.layer_obs_integrable
#check @SHEUnified.Group19.layer_drift_balance
#print axioms SHEUnified.Group19.layer_drift_balance
#check @SHEUnified.Group19.layer_obs_adapted
#print axioms SHEUnified.Group19.layer_obs_adapted
