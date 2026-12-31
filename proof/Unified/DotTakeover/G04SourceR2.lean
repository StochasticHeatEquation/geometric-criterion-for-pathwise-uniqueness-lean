import Unified.DotTakeover.G04CanonicalR1
import Unified.DotTakeover.G04CoreR1
import Unified.DotTakeover.G04Stopped
import Unified.RenewPRMBase
import SheTheorem.PredictableRead
import SheTheorem.StoppedField
open MeasureTheory Set Filter Unified Unified.Stable
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Recovery

variable {j : Index} {α γ ε L B : ℝ}

theorem initial (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) :
    ∃ μ : FiniteMeasure ℝ, μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      mass μ = ∫ y, f y := by
  let ν := volume.withDensity (fun y => ENNReal.ofReal (f y))
  have hi : Integrable f := hs.continuous.integrable_of_hasCompactSupport hc
  have e : ν univ = ENNReal.ofReal (∫ y, f y) := by
    rw [show ν = volume.withDensity (fun y => ENNReal.ofReal (f y)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  have hν : IsFiniteMeasure ν := ⟨e.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨⟨ν,hν⟩,rfl,?_⟩
  change (ν univ).toReal = _
  rw [e,ENNReal.toReal_ofReal (integral_nonneg hf)]

/-- Dilation of the stable mark measure, retaining arbitrary Borel mark tests.
The factor x^(1+j) in the density loses exactly one power to the Jacobian. -/
theorem dilate (j : Index) {x : ℝ} (hx : 0 < x)
    {A : Set ℝ} (hA : MeasurableSet A) :
    marks j ((fun z => x * z) ⁻¹' A) = ENNReal.ofReal (x ^ j.val) * marks j A := by
  rw [marks,withDensity_apply _ ((measurable_const_mul x) hA),
    Measure.restrict_restrict ((measurable_const_mul x) hA),
    withDensity_apply _ hA,Measure.restrict_restrict hA]
  exact Core.dilate volume (coefficient j) j.val hx (Real.map_volume_mul_left hx.ne') hA

/-- Dilation by the factor v^(α/j) gives the required physical mark. -/
def shift (j : Index) (α : ℝ) (r : ℝ≥0) (z : ℝ) := (r:ℝ) ^ (α / j.val) * z

theorem push (j : Index) (ha : 0 < α) (r : ℝ≥0) {A : Set ℝ}
    (hA : MeasurableSet A) (hz : 0 ∉ A) :
    marks j (shift j α r ⁻¹' A) = marks j A * ((r:ℝ≥0∞) ^ α) := by
  have hj := zero_lt_one.trans j.property.1
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ r from bot_le) with h|h
  · subst r
    have he : shift j α 0 ⁻¹' A = ∅ := by
      ext z
      simp [shift,Real.zero_rpow (div_pos ha hj).ne',hz]
    rw [he,measure_empty,ENNReal.coe_zero,ENNReal.zero_rpow_of_pos ha,mul_zero]
  have hr : 0 < (r:ℝ) := h
  change marks j ((fun z => (r:ℝ) ^ (α / j.val) * z) ⁻¹' A) = _
  rw [dilate j (Real.rpow_pos_of_pos hr (α / j.val)) hA,
    Core.shifted_power j.val α hj ha r,mul_comm]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {v : Paths.Field Ω} {σ η : Ω → WithTop ℝ≥0}
    {T : ℝ≥0} {A : Set ℝ}

def admitted (j : Index) (α : ℝ) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0)
    (T : ℝ≥0) (A : Set ℝ) : Set (Ω × Point) :=
  {z | z.2.1 ∈ Ioc 0 (endTime T σ z.1) ∧
    shift j α (v z.2.1 z.1 z.2.2.1) z.2.2.2 ∈ A}

theorem pred (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hA : MeasurableSet A) :
    MarkedPredictable F ((admitted j α v σ T A).indicator (fun _ => (1:ℝ))) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hV : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => v q.1.1 q.1.2 q.2) := hv
  have ht : Measurable (fun q : ℝ≥0 × Ω => q.1) :=
    SheTheorem.Picard.predictable_time (F := F)
  have hstop : MeasurableSet {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime T σ q.2)} := by
    have eq : {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime T σ q.2)} =
        {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ σ q.2} ∩
        {q : ℝ≥0 × Ω | q.1 ≤ T} := by
      ext q
      exact Core.closed_interval T q.1 (σ q.2) _ (coe_end T σ q.2)
    rw [eq]
    exact (SheTheorem.predictable_stochasticInterval hs).inter (measurableSet_le ht measurable_const)
  have hval : Measurable (fun q : (ℝ≥0 × Ω) × ℝ × ℝ =>
      shift j α (v q.1.1 q.1.2 q.2.1) q.2.2) :=
    ((measurable_coe_nnreal_real.comp
      (hV.comp (measurable_fst.prodMk measurable_snd.fst))).pow_const _).mul measurable_snd.snd
  exact Measurable.indicator measurable_const
    ((measurable_fst hstop).inter (hval hA))

/-- Pathwise section equality on the same clock, including the time endpoint.
A may be any measurable subset of the closed cutoff band. -/
theorem section_mass (j : Index) (ha : 0 < α)
    (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hA : MeasurableSet A) (hz : 0 ∉ A) (hf : marks j A ≠ ∞) (T : ℝ≥0) (ω : Ω) :
    intensity j (Prod.mk ω ⁻¹' admitted j α v σ T A) =
      marks j A * occ α v σ T ω univ := by
  have h := pred (j := j) (α := α) (T := T) hv hs hA
  have hm := (MarkedPRM.CountProof.set_measurable h).preimage
    (show Measurable (Prod.mk ω : Point → Ω × Point) from measurable_prodMk_left)
  rw [occ_eq ha.le,ClockRoot.accrued,Clock.spaceTime,
    lintegral_prod _ (Clock.measurable_power hv _ ω).aemeasurable,
    Clock.time_comap,← lintegral_const_mul' _ _ hf,
    intensity,Measure.prod_apply hm,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  rw [Measure.prod_apply (measurable_prodMk_left hm)]
  by_cases htime : s ∈ Ioc 0 (endTime T σ ω)
  · rw [indicator_of_mem htime,← lintegral_const_mul' _ _ hf]
    apply lintegral_congr
    intro y
    simp only [admitted,preimage_ofPred_eq,htime,true_and,Clock.power,Real.toNNReal_coe]
    exact push j ha (v s ω y) hA hz
  · rw [indicator_of_notMem htime]
    simp only [admitted,preimage_ofPred_eq,htime,false_and,ofPred_false,preimage_empty,
      measure_empty,lintegral_zero]


/-- Exact count compensation for a predictable section, without a fixed
finite-intensity rectangle and without assuming finite expected energy. -/
theorem count_sections (D : MarkedPRM j P F) {E : Set (Ω × Point)}
    (h : MarkedPredictable F (E.indicator (fun _ => (1:ℝ)))) :
    AEMeasurable (fun ω => D.N ω (Prod.mk ω ⁻¹' E)) P ∧
    (∫⁻ ω, D.N ω (Prod.mk ω ⁻¹' E) ∂P) = (P.prod (intensity j)) E := by
  apply Shift.count_lift
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold Shift.predSet
  have he : {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ E} =
      (fun p : (ℝ≥0 × Ω) × ℝ × ℝ =>
        E.indicator (fun _ => (1:ℝ)) (p.1.2,p.1.1,p.2)) ⁻¹' {1} := by
    ext p
    by_cases hp : (p.1.2,p.1.1,p.2) ∈ E <;> simp [hp]
  rw [he]
  exact h (measurableSet_singleton _)

/-- Both cutoffs on the same source. No enumeration or independent mark
list is needed for the count or for the a.s. finiteness. -/
theorem finite_count (D : MarkedPRM j P F) [F.IsRightContinuous]
    (ha : 0 < α) (he : 0 < ε) (hv : Paths.PredictableField F.predictable v)
    (ht : IsStoppingTime F η) (T : ℝ≥0) (B : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) (sub : A ⊆ Ici ε) :
    let τ := first η T α v B
    let U := admitted j α v τ T A
    let M := fun ω => D.N ω (Prod.mk ω ⁻¹' U)
    AEMeasurable M P ∧
    (∫⁻ ω, M ω ∂P) = marks j A * (∫⁻ ω, occ α v τ T ω univ ∂P) ∧
    (∫⁻ ω, M ω ∂P) ≤ marks j A * ENNReal.ofReal B ∧
    (∀ᵐ ω ∂P, M ω < ∞) := by
  let τ := first η T α v B
  let U := admitted j α v τ T A
  let M := fun ω => D.N ω (Prod.mk ω ⁻¹' U)
  have hτ : IsStoppingTime F τ := first_stop ht hv
  have hz : 0 ∉ A := fun h0 => he.not_ge (sub h0)
  have hf : marks j A < ∞ := by
    have : IsFiniteMeasure ((Branch.stable j).rate ε) := Branch.rate_finite _ he
    have h₀ := measure_lt_top ((Branch.stable j).rate ε) univ
    change (marks j).restrict (Ici ε) univ < ∞ at h₀
    rw [Measure.restrict_apply_univ] at h₀
    exact lt_of_le_of_lt (measure_mono sub) h₀
  have hp : MarkedPredictable F (U.indicator (fun _ => (1:ℝ))) := pred hv hτ hA
  obtain ⟨hm, hc⟩ := count_sections D hp
  have eq : (∫⁻ ω, M ω ∂P) = marks j A * ∫⁻ ω, occ α v τ T ω univ ∂P := by
    refine hc.trans ?_
    rw [Measure.prod_apply (MarkedPRM.CountProof.set_measurable hp),
      ← lintegral_const_mul' _ _ hf.ne]
    exact lintegral_congr fun ω => section_mass j ha hv hτ hA hz hf.ne T ω
  have bound : (∫⁻ ω, M ω ∂P) ≤ marks j A * ENNReal.ofReal B := by
    rw [eq]
    have hclock : (∫⁻ ω, occ α v τ T ω univ ∂P) ≤ ENNReal.ofReal B := by
      refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal B)
        (fun ω => first_cap (η := η) (T := T) (v := v) (B := B) ha.le ω)) ?_
      simp
    exact mul_le_mul_of_nonneg_left hclock bot_le
  have fin : (∫⁻ ω, M ω ∂P) ≠ ∞ :=
    (lt_of_le_of_lt bound (ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top)).ne
  exact ⟨hm,eq,bound,ae_lt_top' hm fin⟩

end G04.Dual.Recovery


namespace G04.Dual.SourceR2
open G04.Dual.Recovery
variable {α ε : ℝ}
variable {j : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}
abbrev Domain (Ω : Type*) := (ℝ≥0 × Ω) × ℝ × ℝ

def view (q : Ω × Point) : Domain Ω := ((q.2.1,q.1),q.2.2)

theorem view_meas (F : Filtration ℝ≥0 m) :
    Measurable[m.prod inferInstance,F.predictable.prod inferInstance] (view (Ω := Ω)) := by
  have h : Measurable[m.prod inferInstance,F.predictable]
      (fun q : Ω × Point => (q.2.1,q.1)) :=
    (measurable_snd.fst.prodMk measurable_fst).mono le_rfl (SheTheorem.predictable_le_ambient F)
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact h.prodMk measurable_snd.snd

theorem graph (D : MarkedPRM j P F) {g : Domain Ω → ℝ≥0∞}
    (hg : Measurable[F.predictable.prod inferInstance] g) :
    AEMeasurable (fun ω => ∫⁻ p, g (view (ω,p)) ∂D.N ω) P ∧
    (∫⁻ ω, ∫⁻ p, g (view (ω,p)) ∂D.N ω ∂P) =
      ∫⁻ z, g (view z) ∂P.prod (intensity j) := by
  refine Measurable.ennreal_induction (motive := fun g =>
    AEMeasurable (fun ω => ∫⁻ p, g (view (ω,p)) ∂D.N ω) P ∧
    (∫⁻ ω, ∫⁻ p, g (view (ω,p)) ∂D.N ω ∂P) =
      ∫⁻ z, g (view z) ∂P.prod (intensity j)) ?_ ?_ ?_ hg
  · intro c s hs
    let A := view ⁻¹' s
    have hA : Shift.predSet F A := hs
    obtain ⟨hm,he⟩ := Shift.count_lift D hA
    have eq (ω : Ω) : (∫⁻ p, s.indicator (fun _ => c) (view (ω,p)) ∂D.N ω) =
        c * D.N ω (Prod.mk ω ⁻¹' A) := by
      change (∫⁻ p, (Prod.mk ω ⁻¹' A).indicator (fun _ => c) p ∂D.N ω) = _
      rw [lintegral_indicator (hA.meas.preimage measurable_prodMk_left),setLIntegral_const]
    simp_rw [eq]
    refine ⟨aemeasurable_const.mul hm,?_⟩
    change _ = ∫⁻ z, A.indicator (fun _ => c) z ∂P.prod (intensity j)
    rw [lintegral_const_mul'' _ hm,he,lintegral_indicator hA.meas,setLIntegral_const]
  · intro f g _ hf _ ih ik
    have h := hf.comp (view_meas F)
    have eq (ω : Ω) : (∫⁻ p, (f+g) (view (ω,p)) ∂D.N ω) =
        (∫⁻ p, f (view (ω,p)) ∂D.N ω) + ∫⁻ p, g (view (ω,p)) ∂D.N ω :=
      lintegral_add_left (h.comp measurable_prodMk_left) _
    simp_rw [eq]
    refine ⟨ih.1.add ik.1,?_⟩
    rw [lintegral_add_left' ih.1,ih.2,ik.2]
    exact (lintegral_add_left h _).symm
  · intro f hf mon ih
    have eq (ω : Ω) : (∫⁻ p, ⨆ n, f n (view (ω,p)) ∂D.N ω) =
        ⨆ n, ∫⁻ p, f n (view (ω,p)) ∂D.N ω :=
      lintegral_iSup (fun n => ((hf n).comp (view_meas F)).comp measurable_prodMk_left)
        (fun _ _ h p => mon h (view (ω,p)))
    simp_rw [eq]
    refine ⟨AEMeasurable.iSup (fun n => (ih n).1),?_⟩
    rw [lintegral_iSup' (fun n => (ih n).1)
      (ae_of_all _ fun ω _ _ h => lintegral_mono (fun p => mon h (view (ω,p)))),
      lintegral_iSup (f := fun n z => f n (view z)) (fun n => (hf n).comp (view_meas F)) (fun _ _ h z => mon h (view z))]
    exact iSup_congr fun n => (ih n).2

theorem physical_mark (j : Index) (ha : 0 < α) (he : 0 < ε) (r : ℝ≥0)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ z, (Ici ε).indicator k (shift j α r z) ∂marks j) =
      (∫⁻ z in Ici ε, k z ∂marks j) * (r:ℝ≥0∞) ^ α := by
  have hS : Measurable (shift j α r) := measurable_const_mul _
  have eq : ((marks j).map (shift j α r)).restrict (Ici ε) =
      ((r:ℝ≥0∞)^α) • ((marks j).restrict (Ici ε)) := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply hS (hA.inter measurableSet_Ici),
      push j ha r (hA.inter measurableSet_Ici) (fun h0 => he.not_ge h0.2),
      smul_apply, Measure.restrict_apply hA, smul_eq_mul, mul_comm]
  rw [← lintegral_map (hk.indicator measurableSet_Ici) hS,
    lintegral_indicator measurableSet_Ici, eq, lintegral_smul_measure, smul_eq_mul,mul_comm]

variable {v : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    {k : ℝ → ℝ≥0∞} {H : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞}

def paid (j : Index) (α ε : ℝ) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0)
    (T : ℝ≥0) (H : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞) (k : ℝ → ℝ≥0∞)
    (q : Domain Ω) : ℝ≥0∞ :=
  (Ioc 0 (endTime T σ q.1.2)).indicator
    (fun t => H ((t,q.1.2),q.2.1) *
      (Ici ε).indicator k (shift j α (v t q.1.2 q.2.1) q.2.2)) q.1.1

theorem paid_meas (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hH : Measurable[F.predictable.prod inferInstance] H) (hk : Measurable k) :
    Measurable[F.predictable.prod inferInstance] (paid j α ε v σ T H k) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hV : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => v q.1.1 q.1.2 q.2) := hv
  have ht : Measurable (fun q : ℝ≥0 × Ω => q.1) :=
    SheTheorem.Picard.predictable_time (F := F)
  have hstop : MeasurableSet {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime T σ q.2)} := by
    have eq : {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime T σ q.2)} =
        {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ σ q.2} ∩
        {q : ℝ≥0 × Ω | q.1 ≤ T} := by
      ext q
      exact Core.closed_interval T q.1 (σ q.2) _ (coe_end T σ q.2)
    rw [eq]
    exact (SheTheorem.predictable_stochasticInterval hs).inter (measurableSet_le ht measurable_const)
  have hval : Measurable (fun q : Domain Ω =>
      shift j α (v q.1.1 q.1.2 q.2.1) q.2.2) :=
    ((measurable_coe_nnreal_real.comp
      (hV.comp (measurable_fst.prodMk measurable_snd.fst))).pow_const _).mul measurable_snd.snd
  exact ((hH.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((hk.indicator measurableSet_Ici).comp hval)).indicator (measurable_fst hstop)

def atReal (H : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞) (ω : Ω) (p : ℝ × ℝ) :=
  H ((p.1.toNNReal,ω),p.2)

theorem section_eq (j : Index) (ha : 0 < α) (he : 0 < ε)
    (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hH : Measurable[F.predictable.prod inferInstance] H) (hk : Measurable k)
    (hf : (∫⁻ z in Ici ε, k z ∂marks j) ≠ ∞) (T : ℝ≥0) (ω : Ω) :
    (∫⁻ p, paid j α ε v σ T H k (view (ω,p)) ∂intensity j) =
    (∫⁻ z in Ici ε, k z ∂marks j) * (∫⁻ p, atReal H ω p ∂occ α v σ T ω) := by
  have hm : Measurable (fun p : Point => paid j α ε v σ T H k (view (ω,p))) :=
    ((paid_meas hv hs hH hk).comp (view_meas F)).comp measurable_prodMk_left
  have hh : Measurable (atReal H ω) :=
    (hH.mono (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl).comp
      (((measurable_fst.real_toNNReal).prodMk measurable_const).prodMk measurable_snd)
  have hd : (fun p : ℝ × ℝ => ENNReal.ofReal ((v p.1.toNNReal ω p.2 : ℝ) ^ α)) =
      Clock.power v α ω := by
    funext p
    rw [Clock.power, ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) ha.le,
      ENNReal.ofReal_coe_nnreal]
  have hw := Clock.measurable_power hv α ω
  rw [occ,← Measure.prod_restrict,Measure.restrict_univ, hd,
    lintegral_withDensity_eq_lintegral_mul _ hw hh,
    lintegral_prod _ (hw.mul hh).aemeasurable, Clock.time_comap,
    ← lintegral_const_mul' _ _ hf, ← lintegral_indicator measurableSet_Ioc,
    intensity, lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro s
  rw [lintegral_prod (fun y => paid j α ε v σ T H k (view (ω,s,y))) (hm.comp measurable_prodMk_left).aemeasurable]
  by_cases ht : s ∈ Ioc 0 (endTime T σ ω)
  · rw [indicator_of_mem ht, ← lintegral_const_mul' _ _ hf]
    apply lintegral_congr
    intro y
    simp only [paid,view,indicator_of_mem ht,Clock.power,atReal,Pi.mul_apply,Real.toNNReal_coe]
    have hk' : Measurable (fun z => (Ici ε).indicator k (shift j α (v s ω y) z)) :=
      (hk.indicator measurableSet_Ici).comp (measurable_const_mul _)
    rw [lintegral_const_mul _ hk',
      physical_mark j ha he _ hk]
    ac_rfl
  · simp only [paid,view,indicator_of_notMem ht,lintegral_zero]

/-- Same N, same filtration, closed stopping endpoint. The right factor is
the physical stopped occupation measure of exactly the integrand on the left. -/
theorem weighted (D : MarkedPRM j P F) (ha : 0 < α) (he : 0 < ε)
    (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hH : Measurable[F.predictable.prod inferInstance] H) (hk : Measurable k)
    (hf : (∫⁻ z in Ici ε, k z ∂marks j) ≠ ∞) (T : ℝ≥0) :
    AEMeasurable (fun ω => ∫⁻ p, paid j α ε v σ T H k (view (ω,p)) ∂D.N ω) P ∧
    (∫⁻ ω, ∫⁻ p, paid j α ε v σ T H k (view (ω,p)) ∂D.N ω ∂P) =
      (∫⁻ z in Ici ε, k z ∂marks j) * (∫⁻ ω, ∫⁻ p, atReal H ω p ∂occ α v σ T ω ∂P) := by
  have hm := paid_meas (j := j) (α := α) (ε := ε) (T := T) hv hs hH hk
  obtain ⟨h1,h2⟩ := graph D hm
  refine ⟨h1,h2.trans ?_⟩
  rw [lintegral_prod (fun z => paid j α ε v σ T H k (view z))
    (hm.comp (view_meas F)).aemeasurable, ← lintegral_const_mul' _ _ hf]
  exact lintegral_congr (section_eq j ha he hv hs hH hk hf T)

end G04.Dual.SourceR2

namespace G04.Dual.SourceR2
open G04.Dual.Recovery G04.Canonical
open SHEClosed.Actual.Tight (sourceFiltration sourceLaw Source points rain)
variable {α γ ε L : ℝ}

/-- A single concrete source, selected before all horizons and test
weights. This constructs the source and its compensator for every
predictable proposal, without asserting existence of an interlacing. -/
theorem from_f (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (hj : 1 < α * γ) (he : 0 < ε ∧ ε ≤ 1)
    (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hc : HasCompactSupport f) (hL : 1 + (∫ y, f y) < L) :
    let j := dualIndex ha hγ hj
    let D := driver ha hγ hj
    let P := sourceLaw j
    let F := sourceFiltration j
    ∃ μ : FiniteMeasure ℝ,
      μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      mass μ = (∫ y, f y) ∧ 1 + mass μ < L ∧
      D.N = rain ∘ points j ∧ F.IsComplete P ∧ F.IsRightContinuous ∧
      ∀ (T : ℝ≥0) (B : ℝ), 0 < B →
      ∀ (v : Paths.Field (Source j)) (η : Source j → WithTop ℝ≥0),
      Paths.PredictableField F.predictable v → IsStoppingTime F η →
      let σ := first η T α v B
      let U := admitted j α v σ T (Ici ε)
      let M := fun ω => D.N ω (Prod.mk ω ⁻¹' U)
      IsStoppingTime F σ ∧ AEMeasurable M P ∧
      (∫⁻ ω, M ω ∂P) = marks j (Ici ε) * (∫⁻ ω, occ α v σ T ω univ ∂P) ∧
      (∫⁻ ω, M ω ∂P) ≤ marks j (Ici ε) * ENNReal.ofReal B ∧
      (∀ᵐ ω ∂P, M ω < ∞) ∧
      ∀ (H : (ℝ≥0 × Source j) × ℝ → ℝ≥0∞) (k : ℝ → ℝ≥0∞),
        Measurable[F.predictable.prod inferInstance] H → Measurable k →
        (∫⁻ z, k z ∂(Branch.stable j).rate ε) ≠ ∞ →
        AEMeasurable (fun ω => ∫⁻ p, paid j α ε v σ T H k (view (ω,p)) ∂D.N ω) P ∧
        (∫⁻ ω, ∫⁻ p, paid j α ε v σ T H k (view (ω,p)) ∂D.N ω ∂P) =
          (∫⁻ z, k z ∂(Branch.stable j).rate ε) *
            (∫⁻ ω, ∫⁻ p, atReal H ω p ∂occ α v σ T ω ∂P) := by
  let j := dualIndex ha hγ hj
  have hrc : (sourceFiltration j).IsRightContinuous :=
    SHEClosed.Actual.Tight.usual_rc (P := sourceLaw j) (SHEClosed.Actual.Tight.recorded j)
  have hco : (sourceFiltration j).IsComplete (sourceLaw j) :=
    SHEClosed.Actual.Tight.usual_complete (P := sourceLaw j) (SHEClosed.Actual.Tight.recorded j)
  obtain ⟨μ, hμ,hm⟩ := initial f hf hs hc
  refine ⟨μ,hμ,hm,by rwa [hm],rfl,hco,hrc,?_⟩
  intro T B _ v η hv hη
  have hα := zero_lt_one.trans ha.1
  obtain ⟨h1,h2,h3,h4⟩ := finite_count (driver ha hγ hj) hα he.1 hv hη T B
    measurableSet_Ici (Subset.refl (Ici ε))
  have hσ : IsStoppingTime (sourceFiltration j) (first η T α v B) := first_stop hη hv
  refine ⟨hσ,h1,h2,h3,h4,?_⟩
  intro H k hH hk hfin
  exact weighted (driver ha hγ hj) hα he.1 hv hσ hH hk hfin T

end G04.Dual.SourceR2
