import CMRecord
import Actual.WhiteFuture
import Unified.CoupleWhitePaths

/-! Product canonical realization, completion and right-continuous history.
The auxiliary space may carry any independent initial random element. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

namespace Canon
variable {E : Type*} [n : MeasurableSpace E]
  (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]

def base : Measure (NoiseRecord × E) := (P.map (totalWhite W)).prod ν

abbrev Sample := NullMeasurableSpace (NoiseRecord × E) (base W ν)
abbrev law : Measure (Sample W ν) := (base W ν).completion

def encode : Ω × E → NoiseRecord × E := Prod.map (totalWhite W) id

theorem encode_mp : MeasurePreserving (encode (E:=E) W) (P.prod ν) (base W ν) := by
  refine ⟨(total_meas W).prodMap measurable_id,?_⟩
  rw [encode,← Measure.map_prod_map _ _ (total_meas W) measurable_id,Measure.map_id]
  rfl

instance prob : IsProbabilityMeasure (law W ν) := by
  refine ⟨?_⟩
  change base W ν univ = 1
  rw [← (encode_mp W ν).map_eq,Measure.map_apply (encode_mp W ν).measurable MeasurableSet.univ,
    preimage_univ,measure_univ]

def input (x : Sample W ν) : NoiseRecord × E := x

theorem input_meas : Measurable (input W ν) :=
  (measurable_id.nullMeasurable (μ:=base W ν)).measurable'

def start (x : Sample W ν) := (input W ν x).2
def noise (A : NoiseSet) (x : Sample W ν) := (input W ν x).1 A

theorem noise_meas (A : NoiseSet) : Measurable (noise W ν A) :=
  (measurable_pi_apply A).comp (input_meas W ν).fst

abbrev Past (t : ℝ≥0) := {A : NoiseSet // ∀ z ∈ A.carrier, z.1 ≤ (t:ℝ)}

def raw : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample W ν)) where
  seq t := MeasurableSpace.comap (start W ν) n ⊔
    ⨆ A : Past t, MeasurableSpace.comap (noise W ν A.val) inferInstance
  mono' s t h := sup_le_sup le_rfl (iSup_le fun A =>
    le_iSup (fun B : Past t => MeasurableSpace.comap (noise W ν B.val) inferInstance)
      ⟨A.val,fun z hz => (A.property z hz).trans (NNReal.coe_le_coe.mpr h)⟩)
  le' t := sup_le (input_meas W ν).snd.comap_le (iSup_le fun A => (noise_meas W ν A.val).comap_le)

abbrev history := usual (law W ν) (raw W ν)

theorem start_raw (t : ℝ≥0) : Measurable[raw W ν t] (start W ν) :=
  Measurable.of_comap_le le_sup_left

theorem noise_raw (t : ℝ≥0) (A : NoiseSet) (ha : ∀ z ∈ A.carrier, z.1 ≤ (t:ℝ)) :
    Measurable[raw W ν t] (noise W ν A) :=
  Measurable.of_comap_le ((le_iSup (fun B : Past t =>
    MeasurableSpace.comap (noise W ν B.val) inferInstance) ⟨A,ha⟩).trans le_sup_right)

theorem start_past (t : ℝ≥0) : Measurable[history W ν t] (start W ν) :=
  (start_raw W ν t).mono (le_usual (P:=law W ν) (raw W ν) t) le_rfl

def T (φ : PlaneL) (x : Sample W ν) : Sample W ν := (translate φ (input W ν x).1,start W ν x)

@[simp] theorem start_T (φ : PlaneL) (x : Sample W ν) :
    start W ν (T W ν φ x) = start W ν x := rfl

theorem noise_T (φ : PlaneL) (A : NoiseSet) (x : Sample W ν) :
    noise W ν A (T W ν φ x) = noise W ν A x + ∫ z in A.carrier, φ z ∂volume :=
  translate_apply φ _ A

theorem raw_CM (φ : PlaneL) :
    QuasiMeasurePreserving (Prod.map (translate φ) (id : E → E)) (base W ν) (base W ν) :=
  (record_CM W φ).prodMap (QuasiMeasurePreserving.id ν)

def rawSet (A : Set (Sample W ν)) : Set (NoiseRecord × E) := A

theorem measurable_T (φ : PlaneL) : Measurable (T W ν φ) := by
  intro s hs
  exact (show NullMeasurableSet (rawSet W ν s) (base W ν) from hs).preimage (raw_CM W ν φ)

theorem qmp_T (φ : PlaneL) : QuasiMeasurePreserving (T W ν φ) (law W ν) (law W ν) := by
  refine ⟨(measurable_T W ν φ).aemeasurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs h
  rw [Measure.map_apply (measurable_T W ν φ) hs]
  exact (raw_CM W ν φ).preimage_null h

theorem T_inverse (φ : PlaneL) : Function.LeftInverse (T W ν (-φ)) (T W ν φ) := by
  intro x
  change (translate (-φ) (translate φ (input W ν x).1),(input W ν x).2) = input W ν x
  apply Prod.ext
  · funext A
    simp [translate,inner_neg_right]
  · rfl

theorem raw_T (φ : PlaneL) (t : ℝ≥0) :
    @Measurable _ _ (raw W ν t) (raw W ν t) (T W ν φ) := by
  apply measurable_iff_comap_le.mpr
  change (MeasurableSpace.comap (T W ν φ) (MeasurableSpace.comap (start W ν) n ⊔
    ⨆ A : Past t, MeasurableSpace.comap (noise W ν A.val) inferInstance)) ≤ raw W ν t
  rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  exact sup_le (start_raw W ν t).comap_le (iSup_le fun A =>
    ((noise_raw W ν t A.val A.property).add
      (measurable_const (a:=⟪ind A.val,φ⟫))).comap_le)

theorem past_T (φ : PlaneL) (t : ℝ≥0) :
    @Measurable _ _ (history W ν t) (history W ν t) (T W ν φ) := by
  intro s hs
  unfold history usual at hs ⊢
  rw [Filtration.rightCont_eq] at hs ⊢
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro v
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro hv
  have ha : MeasurableSet[aug (law W ν) (raw W ν v)] s :=
    MeasurableSpace.measurableSet_iInf.mp (MeasurableSpace.measurableSet_iInf.mp hs v) hv
  obtain ⟨a,ha,he⟩ := ha
  exact ⟨_,raw_T W ν φ v ha,(qmp_T W ν φ).preimage_ae_eq he⟩

def encodeTo (x : Ω × E) : Sample W ν := encode W x

theorem encode_at (t : ℝ≥0) :
    @Measurable (Ω × E) (Sample W ν) ((F t).prod n) (raw W ν t) (encodeTo W ν) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (encodeTo W ν)
    (MeasurableSpace.comap (start W ν) n ⊔ ⨆ A : Past t,
      MeasurableSpace.comap (noise W ν A.val) inferInstance) ≤ (F t).prod n
  rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  letI : MeasurableSpace Ω := F t
  exact sup_le measurable_snd.comap_le (iSup_le fun A =>
    ((W.past t A.val A.property).comp measurable_fst).comap_le)

section Driver
variable [F.IsComplete P] [F.IsRightContinuous]

theorem past_section (t : ℝ≥0) {S : Set (NoiseRecord × E)}
    (hs : MeasurableSet[history W ν t] S) :
    Measurable[F t] (fun ω => ν (Prod.mk ω ⁻¹' (encode W ⁻¹' S))) := by
  intro C hC
  apply @Filtration.IsRightContinuous.RC _ _ _ _ F _ t
  rw [Filtration.rightCont_eq]
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro s
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro hts
  have hle : history W ν t ≤ aug (law W ν) (raw W ν s) := by
    unfold history usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le s (iInf_le_of_le hts le_rfl)
  obtain ⟨A,ha,he⟩ := hle _ hs
  have h0 : S =ᵐ[base W ν] A := he
  have h1 := (encode_mp W ν).quasiMeasurePreserving.preimage_ae_eq h0
  have h2 : (fun ω => ν (Prod.mk ω ⁻¹' (encode W ⁻¹' S))) =ᵐ[P]
      (fun ω => ν (Prod.mk ω ⁻¹' (encode W ⁻¹' A))) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with ω hw
    exact measure_congr hw
  have hm : Measurable[F s] (fun ω => ν (Prod.mk ω ⁻¹' (encode W ⁻¹' A))) := by
    have hA : MeasurableSet[(F s).prod n] (encode W ⁻¹' A) := encode_at W ν s ha
    exact @measurable_measure_prodMk_left Ω E (F s) n ν _ _ hA
  exact ((aug_meas hm h2).mono (aug_filter (P:=P) F s) le_rfl) hC

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem full_measure {A : Set (Sample W ν)} (h : MeasurableSet A) :
    law W ν A = (P.prod ν) (encode W ⁻¹' A) := by
  have ha : NullMeasurableSet (rawSet W ν A) (base W ν) := h
  have hp := encode_mp W ν
  change base W ν (rawSet W ν A) = _
  rw [← hp.map_eq] at ha ⊢
  exact Measure.map_apply₀ hp.measurable.aemeasurable ha

theorem future_indep (t : ℝ≥0) :
    Indep (history W ν t) (futureNoise (noise W ν) t) (law W ν) := by
  rw [Indep_iff]
  intro S D hS hD
  have ms := (history W ν).le t S hS
  have md : MeasurableSet D := (show futureNoise (noise W ν) t ≤
    (inferInstance : MeasurableSpace (Sample W ν)) from
      iSup_le fun A => (noise_meas W ν A.val).comap_le) D hD
  obtain ⟨A,ma,ea⟩ := (show NullMeasurableSet (rawSet W ν S) (base W ν) from ms)
  have ea' : S =ᵐ[law W ν] A := ea
  have ha : MeasurableSet[history W ν t] A :=
    (aug_filter (P:=law W ν) (history W ν) t) _ ⟨S,hS,ea'.symm⟩
  have me : MeasurableSet (encode W ⁻¹' A) := (encode_mp W ν).measurable ma
  have hl : (futureNoise (noise W ν) t).comap (encodeTo W ν) ≤
      (futureNoise W.value t).comap (Prod.fst : Ω × E → Ω) := by
    unfold futureNoise
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    exact le_rfl
  obtain ⟨B,hb,eb⟩ := hl (encode W ⁻¹' D) ⟨D,hD,rfl⟩
  have mb := white_future_le W t _ hb
  have ma' := (history W ν).le t A ha
  have ead : S ∩ D =ᵐ[law W ν] A ∩ D := ea'.inter (by rfl)
  rw [measure_congr ead,measure_congr ea',full_measure W ν (ma'.inter md),
      full_measure W ν ma',full_measure W ν md]
  change (Prod.fst : Ω × E → Ω) ⁻¹' B = encode W ⁻¹' rawSet W ν D at eb
  change (P.prod ν) ((encode W ⁻¹' A) ∩ (encode W ⁻¹' rawSet W ν D)) =
    (P.prod ν) (encode W ⁻¹' A) * (P.prod ν) (encode W ⁻¹' rawSet W ν D)
  rw [← eb]
  have ex : (P.prod ν) (Prod.fst ⁻¹' B) = P B :=
    (Measure.map_apply measurable_fst mb).symm.trans
      (congrArg (fun M : Measure Ω => M B) measurePreserving_fst.map_eq)
  rw [ex,Measure.prod_apply (me.inter (measurable_fst mb)),Measure.prod_apply me]
  have eg (ω : Ω) :
      ν (Prod.mk ω ⁻¹' (encode W ⁻¹' A ∩ Prod.fst ⁻¹' B)) =
      B.indicator (fun ω => ν (Prod.mk ω ⁻¹' (encode W ⁻¹' A))) ω := by
    by_cases e : ω ∈ B
    · rw [indicator_of_mem e]
      congr 1
      ext z
      simp [e]
    rw [indicator_of_notMem e,show Prod.mk ω ⁻¹' (encode W ⁻¹' A ∩ Prod.fst ⁻¹' B) = ∅ by
      ext z; simp [e],measure_empty]
  simp_rw [eg]
  rw [lintegral_indicator mb]
  exact cut_expect W hb (past_section W ν t ha)

def driver : WhiteNoise (law W ν) (history W ν) where
  value := noise W ν
  measurable := noise_meas W ν
  past t A h := (noise_raw W ν t A h).mono (le_usual (P:=law W ν) (raw W ν) t) le_rfl
  future := future_indep W ν
  gaussian k A b := by
    obtain ⟨v,hv,he⟩ := W.gaussian k A b
    refine ⟨v,hv,?_⟩
    let f := fun ω => ∑ i, b i * W.value (A i) ω
    let g := fun x => ∑ i, b i * noise W ν (A i) x
    have hf : Measurable f := Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul (W.measurable _)
    have hg : Measurable g := Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul (noise_meas W ν _)
    have mp : MeasurePreserving (Prod.fst : Ω × E → Ω) (P.prod ν) P := measurePreserving_fst
    change (law W ν).map g = _
    rw [← he]
    ext B hB
    rw [Measure.map_apply hg hB,full_measure W ν (hg hB)]
    change (P.prod ν) ((f ∘ Prod.fst) ⁻¹' B) = P.map f B
    rw [← Measure.map_apply (hf.comp measurable_fst) hB,← Measure.map_map hf measurable_fst,mp.map_eq]

end Driver
end Canon
end DotCM

#print axioms DotCM.Canon.qmp_T
#print axioms DotCM.Canon.past_T
#print axioms DotCM.Canon.future_indep
#print axioms DotCM.Canon.driver
