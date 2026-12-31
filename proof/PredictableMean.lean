import TapeTerminal

/- Compensation on the original filtered Poisson space. Derive the
nonnegative Campbell formula by monotone induction from the verified
predictable count identity. No independent random tape is assumed. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Stable ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} (D : MarkedPRM a P F)

noncomputable def rearrange (z : Ω × Point) := ((z.2.1,z.1),z.2.2)

omit [IsProbabilityMeasure P] in
theorem predAmbient {f : (ℝ≥0 × Ω) × ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable[F.predictable.prod inferInstance] f) :
    Measurable (f ∘ rearrange) := by
  have h := hf.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact h.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)

theorem campbell {f : (ℝ≥0 × Ω) × ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable[F.predictable.prod inferInstance] f) :
    AEMeasurable (fun w => ∫⁻ z, f (rearrange (w,z)) ∂D.N w) P ∧
    (∫⁻ w, ∫⁻ z, f (rearrange (w,z)) ∂D.N w ∂P) =
      ∫⁻ p, f (rearrange p) ∂P.prod (Stable.intensity a) := by
  refine Measurable.ennreal_induction (motive:=fun f =>
    AEMeasurable (fun w => ∫⁻ z, f (rearrange (w,z)) ∂D.N w) P ∧
    (∫⁻ w, ∫⁻ z, f (rearrange (w,z)) ∂D.N w ∂P) =
      ∫⁻ p, f (rearrange p) ∂P.prod (Stable.intensity a)) ?_ ?_ ?_ hf
  · intro c U mU
    let E : Set (Ω × Point) := rearrange ⁻¹' U
    have hu : Shift.predSet F E := mU
    have me := hu.meas
    obtain ⟨m,h⟩ := Shift.count_lift D hu
    have e (w : Ω) : (∫⁻ z, U.indicator (fun _ => c) (rearrange (w,z)) ∂D.N w) =
        c * D.N w (Prod.mk w ⁻¹' E) := by
      change (∫⁻ z, (Prod.mk w ⁻¹' E).indicator (fun _ => c) z ∂D.N w) = _
      rw [lintegral_indicator (measurable_prodMk_left me),setLIntegral_const]
    simp_rw [e]
    refine ⟨aemeasurable_const.mul m,?_⟩
    change _ = ∫⁻ p, E.indicator (fun _ => c) p ∂P.prod (Stable.intensity a)
    rw [lintegral_const_mul'' _ m,h,lintegral_indicator me,setLIntegral_const]
  · intro f g _ mf mg ih jh
    have p (w : Ω) : Measurable (fun z => f (rearrange (w,z))) :=
      (predAmbient mf).comp (measurable_prodMk_left (x:=w))
    simp only [Pi.add_apply,lintegral_add_left (p _)]
    refine ⟨ih.1.add jh.1,?_⟩
    rw [lintegral_add_left' ih.1,ih.2,jh.2]
    exact (lintegral_add_left (predAmbient mf) (g ∘ rearrange)).symm
  · intro f mf mono ih
    have p (w : Ω) : (∫⁻ z, ⨆ n, f n (rearrange (w,z)) ∂D.N w) =
        ⨆ n, ∫⁻ z, f n (rearrange (w,z)) ∂D.N w := by
      exact lintegral_iSup (fun n => (predAmbient (mf n)).comp (measurable_prodMk_left (x:=w)))
        (fun _ _ e _ => mono e _)
    simp_rw [p]
    have ma := fun n => (ih n).1
    refine ⟨AEMeasurable.iSup ma,?_⟩
    rw [lintegral_iSup' ma (ae_of_all _ fun _ _ _ e => lintegral_mono (fun _ => mono e _))]
    simp_rw [fun n => (ih n).2]
    exact (lintegral_iSup (fun n => predAmbient (mf n)) (fun _ _ e _ => mono e _)).symm


theorem campbellReal {f : Ω × Point → ℝ}
    (pf : MarkedPredictable F f) (pos : ∀ p, 0 ≤ f p)
    (i : Integrable f (P.prod (Stable.intensity a))) :
    Integrable (fun w => ∫ z, f (w,z) ∂D.N w) P ∧
      Integrable (fun w => ∫ z, f (w,z) ∂Stable.intensity a) P ∧
      (∫ w, ∫ z, f (w,z) ∂D.N w ∂P) = ∫ w, ∫ z, f (w,z) ∂Stable.intensity a ∂P := by
  have pred : Measurable[F.predictable.prod inferInstance]
      (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => f (z.1.2,z.1.1,z.2)) := pf
  have c : AEMeasurable (fun w => ∫⁻ z, ENNReal.ofReal (f (w,z)) ∂D.N w) P ∧
      (∫⁻ w, ∫⁻ z, ENNReal.ofReal (f (w,z)) ∂D.N w ∂P) =
        ∫⁻ p, ENNReal.ofReal (f p) ∂P.prod (Stable.intensity a) :=
    campbell D pred.ennreal_ofReal
  have fin : (∫⁻ w, ∫⁻ z, ENNReal.ofReal (f (w,z)) ∂D.N w ∂P) ≠ ∞ := by
    rw [c.2,← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ pos)]
    exact ENNReal.ofReal_ne_top
  have e (w) : (∫ z, f (w,z) ∂D.N w) =
      (∫⁻ z, ENNReal.ofReal (f (w,z)) ∂D.N w).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => pos _)
      (pf.measurable.comp (measurable_prodMk_left (x:=w))).aestronglyMeasurable
  simp_rw [e]
  refine ⟨integrable_toReal_of_lintegral_ne_top c.1 fin,i.integral_prod_left,?_⟩
  rw [integral_toReal c.1 (ae_lt_top' c.1 fin),c.2,← integral_prod f i]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ pos) i.aestronglyMeasurable).symm

open SHEClosed.Actual
variable {n : ℕ} (L : Limit.Layer a n)

noncomputable def pullRead (f : Ω × Point → ℝ) : Ω × Point → ℝ :=
  (univ ×ˢ Limit.markSet L).indicator (fun p => f (p.1,Limit.relabel L p.2))

omit [IsProbabilityMeasure P] in
theorem pullPredictable {f : Ω × Point → ℝ} (pf : MarkedPredictable F f) :
    MarkedPredictable F (pullRead L f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let B : Set ((ℝ≥0 × Ω) × ℝ × ℝ) := {z | z.2.2 ∈ L.S}
  have mb : MeasurableSet B := measurable_snd.snd L.measurable
  have h : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => f (z.1.2,z.1.1,z.2)) := pf
  have e : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ =>
      (z.1,z.2.1,L.tag z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (L.borel.comp measurable_snd.snd))
  have eq : (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => pullRead L f (z.1.2,z.1.1,z.2)) =
      B.indicator (fun z => f (z.1.2,z.1.1,z.2.1,L.tag z.2.2)) := by
    ext z
    classical
    simp only [pullRead,indicator]
    exact if_congr ⟨fun h => h.2.2.2, fun h => ⟨mem_univ _,mem_univ _,mem_univ _,h⟩⟩ rfl rfl
  unfold MarkedPredictable
  rw [eq]
  exact (h.comp e).indicator mb

omit [IsProbabilityMeasure P] in
theorem pullReadIntegral {f : Ω × Point → ℝ} (mf : Measurable f) (w : Ω) (N : Measure Point) :
    (∫ z, pullRead L f (w,z) ∂N) = ∫ z, f (w,z) ∂Limit.select L N := by
  have e : (fun z => pullRead L f (w,z)) =
      (Limit.markSet L).indicator (fun z => f (w,Limit.relabel L z)) := by
    ext z
    classical
    simp only [pullRead,indicator]
    exact if_congr ⟨fun h => h.2, fun h => ⟨mem_univ _,h⟩⟩ rfl rfl
  rw [e,integral_indicator (Limit.markSet_meas L),Limit.select]
  exact (integral_map_of_stronglyMeasurable (Limit.relabel_meas L)
    (mf.comp (measurable_prodMk_left (x:=w))).stronglyMeasurable).symm

theorem selectedCampbell {f : Ω × Point → ℝ}
    (pf : MarkedPredictable F f) (pos : ∀ p, 0 ≤ f p)
    (i : Integrable f (P.prod (Limit.select L (Stable.intensity a)))) :
    Integrable (fun w => ∫ z, f (w,z) ∂Driven.observed D L w) P ∧
      Integrable (fun w => ∫ z, f (w,z) ∂Limit.select L (Stable.intensity a)) P ∧
      (∫ w, ∫ z, f (w,z) ∂Driven.observed D L w ∂P) =
        ∫ w, ∫ z, f (w,z) ∂Limit.select L (Stable.intensity a) ∂P := by
  have m := Limit.relabel_meas L
  have e := Measure.map_prod_map P ((Stable.intensity a).restrict (Limit.markSet L)) measurable_id m
  rw [Measure.map_id] at e
  have j : Integrable (pullRead L f) (P.prod (Stable.intensity a)) := by
    rw [pullRead, integrable_indicator_iff (MeasurableSet.univ.prod (Limit.markSet_meas L)),
      IntegrableOn,← Measure.prod_restrict, Measure.restrict_univ]
    unfold Limit.select at i
    rw [e] at i
    exact i.comp_measurable (measurable_id.prodMap m)
  have h := campbellReal D (pullPredictable L pf)
    (fun p => indicator_nonneg (fun _ _ => pos _) p) j
  simp_rw [pullReadIntegral L pf.measurable] at h
  exact h

end CriticalGeometry
