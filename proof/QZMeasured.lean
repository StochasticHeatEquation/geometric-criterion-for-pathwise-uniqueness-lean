import QZPhysical

/-! For each fixed h the state and centre vary jointly.  The proof uses
the evaluation sigma algebra on finite measures and permits atoms. -/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal
namespace Unified.QuantZoom
local notation "FM" => FiniteMeasure ℝ
variable {h α j k : ℝ}

theorem Z_meas (k h : ℝ) : Measurable (fun p : FM × ℝ => Z k h p.2 p.1) :=
  (heatMomentMeas zero_lt_one).comp (zoomJoint h k)

private theorem tagged_integral (f : ℝ × ℝ → ℝ≥0∞) (mf : Measurable f) :
    Measurable (fun p : FM × ℝ => ∫⁻ y, f (y,p.2) ∂(p.1 : Measure ℝ)) := by
  let δ := fun x : ℝ => (⟨Measure.dirac x,inferInstance⟩ : FM)
  have md : Measurable δ := Measure.measurable_dirac.subtype_mk
  have joint := FiniteMeasure.measurable_fun_prod.comp
    ((measurable_fst (α := FM) (β := ℝ)).prodMk (md.comp measurable_snd))
  convert (Measure.measurable_lintegral mf).comp joint using 1
  funext p
  change _ = ∫⁻ z, f z ∂(p.1 : Measure ℝ).prod (Measure.dirac p.2)
  rw [Measure.prod_dirac,lintegral_map mf (by fun_prop)]

theorem shapeLaw_meas (j k : ℝ) (hh : 0 < h) :
    Measurable (fun p : FM × ℝ => shapeLaw j k h p.2 p.1) := by
  have me : Measurable (fun p : FM × ℝ => HeatStart.evolve p.1 h p.2) := by
    simpa only [physical_z hh,neg_zero,Real.rpow_zero,one_mul] using Z_meas 0 h
  apply Measure.measurable_of_measurable_coe
  intro A ha
  let T := fun z : ℝ × ℝ => Real.sqrt (shapeC j k / h) * (z.1-z.2)
  have mt : Measurable T := by unfold T; fun_prop
  let w := fun z : ℝ × ℝ => ENNReal.ofReal (heatKernel h (z.2-z.1))
  have mw : Measurable w := ((continuous_heatKernel hh).measurable.comp
    (measurable_snd.sub measurable_fst)).ennreal_ofReal
  have mW := tagged_integral _ (mw.indicator (mt ha))
  convert ((measurable_const (a := (1:ℝ))).div me).ennreal_ofReal.mul mW using 1
  funext p
  let t := fun y : ℝ => T (y,p.2)
  have mt' : Measurable t := mt.comp (measurable_id.prodMk measurable_const)
  change (ENNReal.ofReal (1 / HeatStart.evolve p.1 h p.2) •
    ((p.1 : Measure ℝ).withDensity (fun y => w (y,p.2))).map t) A = _
  rw [smul_apply,smul_eq_mul,Measure.map_apply mt' ha,withDensity_apply _ (mt' ha)]
  congr 1
  rw [← lintegral_indicator (mt' ha)]; rfl

theorem shapeLaw_finite (j k h x : ℝ) (ν : FM) :
    IsFiniteMeasure (shapeLaw j k h x ν) := by
  rcases (HeatStart.nonneg ν h x).eq_or_lt with hz|hp
  · have e : shapeLaw j k h x ν = 0 := by
      unfold HeatStart.evolve at hz
      simp [shapeLaw,Theory08.normalized,← hz]
    rw [e]
    infer_instance
  let : IsProbabilityMeasure (shapeLaw j k h x ν) :=
    Theory08.normalized_probability (fun _ => heatKernel_nonneg _ _) (by fun_prop) hp
  infer_instance

theorem measurable_G : Measurable (fun ν : FM => Theory08.G (ν : Measure ℝ)) := by
  have mg : Measurable Theory08.g := by unfold Theory08.g; fun_prop
  have mv : Measurable (fun ν : FM => (ν : Measure ℝ)) := measurable_subtypeVal
  convert ((Measure.measurable_lintegral mg.ennreal_ofReal).comp mv).ennreal_toReal using 1
  funext ν
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    mg.aestronglyMeasurable

theorem measurable_C : Measurable (fun ν : FM => Theory08.C (ν : Measure ℝ)) := by
  let f := Function.uncurry Theory08.K
  have mf : Measurable f := by unfold f Function.uncurry Theory08.K; fun_prop
  have mp := FiniteMeasure.measurable_fun_prod.comp
    ((measurable_id (α := FM)).prodMk measurable_id)
  convert ((Measure.measurable_lintegral mf.ennreal_ofReal).comp mp).ennreal_toReal using 1
  funext ν
  have i : Integrable f ((ν : Measure ℝ).prod (ν : Measure ℝ)) :=
    (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
      (ae_of_all _ fun z => Theory08.K_bound z.1 z.2)
  have e : Theory08.C (ν : Measure ℝ) = ∫ z, f z ∂(ν : Measure ℝ).prod (ν : Measure ℝ) :=
    (integral_prod f i).symm
  exact e.trans (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => (Real.exp_pos _).le) mf.aestronglyMeasurable)

theorem psi_meas (r : Regime α j k) (P : Polys) (hh : 0 < h) :
    Measurable (fun p : FM × ℝ => psi α j k P h p.2 p.1) := by
  let v := fun p : FM × ℝ => fraction α j k (Z k h p.2 p.1)
  let n := fun p : FM × ℝ => (⟨shapeLaw j k h p.2 p.1,shapeLaw_finite _ _ _ _ _⟩ : FM)
  have mn : Measurable n := (shapeLaw_meas j k hh).subtype_mk
  have mz := Z_meas k h
  have mv : Measurable v :=
    (mz.pow_const (d j k)).div
      ((measurable_const (a := offset α j k)).add (mz.pow_const (d j k)))
  have mem (p : FM × ℝ) : v p ∈ Icc (0:ℝ) 1 := frac_mem r (heatMomentNonneg _ _)
  have mv' : Measurable (fun p => (⟨v p,mem p⟩ : Icc (0:ℝ) 1)) := mv.subtype_mk
  have mr (B : Polynomial ℝ) : Measurable (fun p => R j k B (v p)) :=
    (continuousOn_iff_continuous_domRestrict.mp (R_cont r B)).measurable.comp
      (f := fun p => (⟨v p,mem p⟩ : Icc (0:ℝ) 1)) mv'
  exact (mz.mul (((measurable_const (a := (1:ℝ))).sub mv).pow_const (6 : ℕ))).mul
    (((mr P.S).add ((measurable_C.comp mn).mul (mr P.J))).add
      ((measurable_G.comp mn).mul (mr P.P₀)))

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}

/-- Changing to the càdlàg version is only an integration device. -/
theorem expected_meas (path : Paths.PathData Q F α μ X u) (r : Regime α j k)
    (P : Polys) (hh : 0 < h) : Measurable (expected Q X α j k P h) := by
  obtain ⟨Y,mY,cY,eY⟩ := SHEClosed.Conditional.cadlag_version Q X
    (fun t => path.adapted.measurable) path.cadlag
  have a : Measurable (fun p : (ℝ × ℝ) × Ω => (p.2,p.1.1)) := by fun_prop
  have b := (psi_meas r P hh).comp (((measurePathJoint Y mY cY).comp a).prodMk
    measurable_fst.snd)
  have e : expected Q X α j k P h =
      fun p : ℝ × ℝ => ∫ w, psi α j k P h p.2 (Y p.1.toNNReal w) ∂Q := by
    funext p
    apply integral_congr_ae
    filter_upwards [eY] with w ew
    rw [ew]
  rw [e]
  exact (b.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable

theorem sample_int (path : Paths.PathData Q F α μ X u) (r : Regime α j k)
    {P : Polys} (hh : 0 < h) (p : ℝ × ℝ) {B : ℝ}
    (b : ∀ ν : FM, |psi α j k P h p.2 ν| ≤ B) :
    Integrable (fun w => psi α j k P h p.2 (X p.1.toNNReal w)) Q := by
  have a : Measurable (fun w => (X p.1.toNNReal w,p.2)) :=
    (path.adapted.measurable (i := p.1.toNNReal)).prodMk measurable_const
  exact (integrable_const B).mono' ((psi_meas r P hh).comp a).aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (b _))

end Unified.QuantZoom
