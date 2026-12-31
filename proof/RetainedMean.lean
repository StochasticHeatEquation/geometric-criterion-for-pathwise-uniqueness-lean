import SnapshotBalance

/- Replacing the terminal tape at a mark by its strict past is valid
on the original space, before taking expectations. We may test on any
spatial subregion, independently of the retention region. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Absorption
  Unified.Stable SHEClosed.Actual SHEClosed.Actual.Driven
open scoped NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {n : ℕ}
    (D : MarkedPRM a P F) (L : Limit.Layer a n)
    (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (T : ℝ≥0) {E G : Set ℝ} {A : ℝ}

noncomputable def readRay (E : Set ℝ) (A x : ℝ) (q : Ω × Point) :=
  ray p μ d (block E (recordTape D L q.2.1 q.1)) T A x q.2

theorem readPred [F.IsComplete P] (me : MeasurableSet E) (A x : ℝ) :
    MarkedPredictable F (readRay D L p μ d T E A x) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have tm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => (z.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((Picard.predictable_time (F:=F)).comp measurable_fst)
  have mm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => block E (recordTape D L z.1.1 z.1.2)) :=
    (blockMeas me).comp ((history_pred D L).comp measurable_fst)
  have mf := (field_meas p μ d).comp (mm.prodMk (tm.prodMk measurable_snd.fst))
  have mk : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ =>
      heatKernel (A+((T:ℝ)-z.1.1)) (x-z.2.1)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.add (measurable_const.sub tm))) _ measurable_const
    fun_prop
  exact mk.mul (((measurable_cutoff p.support p.n p.ξ p.γ).comp
    (measurable_snd.fst.prodMk mf)).mul (measurable_snd.snd.max measurable_const))

theorem maskedPred [F.IsComplete P] (me : MeasurableSet E) (mg : MeasurableSet G) (A x : ℝ) :
    MarkedPredictable F ((univ ×ˢ zone n T G).indicator (readRay D L p μ d T E A x)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let B := {z : (ℝ≥0 × Ω) × ℝ × ℝ | (z.1.1,z.2) ∈ zone n T G}
  have mb : MeasurableSet B := (((Picard.predictable_time (F:=F)).comp measurable_fst).prodMk
    measurable_snd) (zoneMeas n T mg)
  let f := readRay D L p μ d T E A x
  have h : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => f (z.1.2,z.1.1,z.2)) :=
    readPred D L p μ d T me A x
  have e : (fun z : (ℝ≥0 × Ω) × ℝ × ℝ =>
      (univ ×ˢ zone n T G).indicator f (z.1.2,z.1.1,z.2)) =
      B.indicator (fun z => f (z.1.2,z.1.1,z.2)) := by
    ext z
    by_cases h : z ∈ B
    · rw [indicator_of_mem h,indicator_of_mem (show (z.1.2,z.1.1,z.2) ∈ univ ×ˢ zone n T G
        from ⟨mem_univ _,h⟩)]
    rw [indicator_of_notMem h,indicator_of_notMem (show (z.1.2,z.1.1,z.2) ∉ univ ×ˢ zone n T G
      from fun hz => h hz.2)]
  unfold MarkedPredictable
  rw [e]
  exact h.indicator mb

theorem maskedIntegrable [F.IsComplete P] (me : MeasurableSet E) (mg : MeasurableSet G)
    (ha : 0 < A) (x : ℝ) :
    Integrable ((univ ×ˢ zone n T G).indicator (readRay D L p μ d T E A x))
      (P.prod (Limit.select L (Stable.intensity a))) := by
  let ν := Limit.select L (Stable.intensity a)
  have h : Boxes n ν := (Limit.boxes D L).2
  have := h.1
  have := zoneFinite h T G
  rw [integrable_indicator_iff (MeasurableSet.univ.prod (zoneMeas n T mg)),IntegrableOn,
    ← Measure.prod_restrict,Measure.restrict_univ]
  refine (integrable_const (heatKernel A 0 * (p.n^p.γ * n))).mono'
    (readPred D L p μ d T me A x).measurable.aestronglyMeasurable ?_
  have inside := (ae_restrict_mem (μ:=ν) (zoneMeas n T mg)).and (ae_restrict_of_ae h.2.2)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=P)).ae inside] with q hq
  unfold readRay
  rw [Real.norm_of_nonneg (rayNonneg _ _ _ _ _ _ _ _)]
  exact mul_le_mul (futurePeak ha (le_add_of_nonneg_right
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hq.1.2.2.1.le))) _)
    ((markBounds p _ q.2).2 hq.2) (markBounds (n:=n) p _ q.2).1 (heatKernel_nonneg _ _)

theorem blockPast {σ : Measure Point} (h : Boxes n σ) (E : Set ℝ)
    {s : ℝ≥0} (hs : s ≤ T) :
    (block E (history n σ s) : Measure Point).restrict (earlier s) =
    (block E (history n σ T) : Measure Point).restrict (earlier s) := by
  let B := {z : Point | z.2.1 ∈ E}
  change ((history n σ s : Measure Point).restrict B).restrict (earlier s) =
    ((history n σ T : Measure Point).restrict B).restrict (earlier s)
  rw [Measure.restrict_comm (earlier_meas _),Measure.restrict_comm (earlier_meas _),
    history_past h hs]

theorem readAtTerminal (E : Set ℝ) {w : Ω} (hw : Boxes n (observed D L w))
    (A x : ℝ) {z : Point} (hz : z ∈ sector n T) :
    readRay D L p μ d T E A x (w,z) =
      ray p μ d (block E (recordTape D L T w)) T A x z := by
  unfold readRay ray strength recordTape
  rw [field_past p μ d (blockPast T hw E hz.2.1.le) (NNReal.coe_pos.mpr hz.1)]


noncomputable def response (E G : Set ℝ) (A x : ℝ) (N : Ω → Measure Point) (w : Ω) :=
  ∫ z in zone n T G, ray p μ d (block E (recordTape D L T w)) T A x z ∂N w

theorem readResponse (E : Set ℝ) (mg : MeasurableSet G) (A x : ℝ) (N : Ω → Measure Point) :
    (fun w => ∫ z, (univ ×ˢ zone n T G).indicator (readRay D L p μ d T E A x) (w,z) ∂N w)
      =ᵐ[P] response D L p μ d T E G A x N := by
  filter_upwards [(Limit.boxes D L).1] with w hw
  have e : (fun z => (univ ×ˢ zone n T G).indicator (readRay D L p μ d T E A x) (w,z)) =
      (zone n T G).indicator (ray p μ d (block E (recordTape D L T w)) T A x) := by
    ext z
    by_cases h : z ∈ zone n T G
    · rw [indicator_of_mem h,indicator_of_mem (show (w,z) ∈ univ ×ˢ zone n T G from ⟨mem_univ _,h⟩)]
      exact readAtTerminal D L p μ d T E hw A x h.2
    rw [indicator_of_notMem h,indicator_of_notMem (show (w,z) ∉ univ ×ˢ zone n T G from fun hz => h hz.2)]
  rw [e,integral_indicator (zoneMeas n T mg)]
  rfl

theorem responseMean [F.IsComplete P] (me : MeasurableSet E) (mg : MeasurableSet G)
    (ha : 0 < A) (x : ℝ) :
    let v := response D L p μ d T E G A x (observed D L)
    let b := response D L p μ d T E G A x (fun _ => Limit.select L (Stable.intensity a))
    Integrable v P ∧ Integrable b P ∧ (∫ w, v w ∂P) = ∫ w, b w ∂P := by
  obtain ⟨i,j,e⟩ := selectedCampbell D L (maskedPred D L p μ d T me mg A x)
    (fun q => indicator_nonneg (fun r _ => rayNonneg _ _ _ _ _ _ _ _) q)
    (maskedIntegrable D L p μ d T me mg ha x)
  have ev := readResponse D L p μ d T E mg A x (observed D L)
  have eb := readResponse D L p μ d T E mg A x (fun _ => Limit.select L (Stable.intensity a))
  exact ⟨i.congr ev,j.congr eb,(integral_congr_ae ev).symm.trans (e.trans (integral_congr_ae eb))⟩

end CriticalGeometry
