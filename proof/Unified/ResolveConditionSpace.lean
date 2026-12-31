import Unified.RebaseStart

/-! Exact conditioning on a positive initial event. The sample space is the
event subtype so all null sets of the conditional law are measurable. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {B : Set Ω}

def conditionedFiltration (_hB : MeasurableSet[F 0] B) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace B) where
  seq t := MeasurableSpace.comap Subtype.val (F t)
  mono' _ _ h := MeasurableSpace.comap_mono (F.mono h)
  le' t := MeasurableSpace.comap_mono (F.le t)

theorem conditioned_subtype (hB : MeasurableSet[F 0] B) (t : ℝ≥0) :
    @Measurable B Ω (conditionedFiltration hB t) (F t) Subtype.val :=
  measurable_iff_comap_le.mpr le_rfl

theorem conditioned_set (hB : MeasurableSet[F 0] B) {t : ℝ≥0} {S : Set B} :
    MeasurableSet[conditionedFiltration hB t] S ↔ MeasurableSet[F t] (Subtype.val '' S) := by
  let : MeasurableSpace Ω := F t
  exact (MeasurableEmbedding.subtypeVal (F.mono bot_le _ hB :
    MeasurableSet[F t] B)).measurableSet_image.symm

instance conditioned_right [F.IsRightContinuous] (hB : MeasurableSet[F 0] B) :
    (conditionedFiltration hB).IsRightContinuous := by
  constructor
  intro t S hS
  apply (conditioned_set hB).mpr
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq] at hS ⊢
  simp only [MeasurableSpace.measurableSet_iInf] at hS ⊢
  exact fun s hs => (conditioned_set hB).mp (hS s hs)

def conditioned (_hB : MeasurableSet[F 0] B) (_hp : P B ≠ 0) : Measure B :=
  (P[|B]).comap Subtype.val

theorem conditioned_apply (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) (S : Set B) :
    conditioned hB hp S = (P B)⁻¹ * P (Subtype.val '' S) := by
  have hb := F.le 0 _ hB
  rw [conditioned,(MeasurableEmbedding.subtypeVal hb).comap_apply,cond_apply hb,
    inter_eq_self_of_subset_right (show Subtype.val '' S ⊆ B by rintro _ ⟨x,_,rfl⟩; exact x.property)]

theorem conditioned_preserving (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    MeasurePreserving Subtype.val (conditioned hB hp) (P[|B]) := by
  have hb := F.le 0 _ hB
  refine ⟨measurable_subtypeVal,?_⟩
  rw [conditioned,(MeasurableEmbedding.subtypeVal hb).map_comap,Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff,cond_apply hb]
  simp [show B ∩ {a | a ∉ B} = ∅ by ext; simp]

theorem conditioned_map (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)
    {E : Type*} [MeasurableSpace E] {X : Ω → E} (hm : Measurable X) :
    (conditioned hB hp).map (fun ω => X ω.val) = (P[|B]).map X := by
  rw [← (conditioned_preserving hB hp).map_eq,Measure.map_map hm measurable_subtypeVal]
  rfl

theorem conditioned_ae (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)
    {R : Ω → Prop} (hr : ∀ᵐ ω ∂P, R ω) : ∀ᵐ ω ∂conditioned hB hp, R ω.val :=
  (conditioned_preserving hB hp).quasiMeasurePreserving.ae (cond_absolutelyContinuous.ae_le hr)

theorem cond_dom (P : Measure Ω) (B : Set Ω) : P[|B] ≤ (P B)⁻¹ • P := by
  intro S
  rw [ProbabilityTheory.cond,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self S) _

variable [IsProbabilityMeasure P]

instance conditioned_probability (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    IsProbabilityMeasure (conditioned hB hp) := by
  constructor
  rw [conditioned_apply,image_univ,Subtype.range_coe,ENNReal.inv_mul_cancel hp (measure_ne_top P B)]

instance conditioned_complete [F.IsComplete P] (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    (conditionedFiltration hB).IsComplete (conditioned hB hp) := by
  constructor
  intro S hS t
  rw [conditioned_apply] at hS
  exact (conditioned_set hB).mpr (Filtration.IsComplete.measurableSet_of_null
    ((mul_eq_zero.mp hS).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top P B))) t)

theorem conditioned_indep (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) {t : ℝ≥0}
    {g : MeasurableSpace Ω} (hg : g ≤ m) (hi : Indep (F t) g P) :
    letI : MeasurableSpace Ω := m
    Indep (conditionedFiltration hB t) (MeasurableSpace.comap Subtype.val g)
      (conditioned hB hp) := by
  let : MeasurableSpace Ω := m
  have hm := conditioned_preserving hB hp
  have he := (Indep_iff _ _ _).mp hi
  rw [Indep_iff]
  intro S T hS hT
  obtain ⟨U,hu,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  obtain ⟨V,hv,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
  have h0 := F.mono (show 0 ≤ t from bot_le) _ hB
  have h1 := F.le t _ hu
  have h2 := hg _ hv
  rw [← preimage_inter,hm.measure_preimage (h1.inter h2).nullMeasurableSet,
    hm.measure_preimage h1.nullMeasurableSet,hm.measure_preimage h2.nullMeasurableSet,
    cond_apply (F.le 0 _ hB),cond_apply (F.le 0 _ hB),cond_apply (F.le 0 _ hB),
    ← inter_assoc,he _ _ (h0.inter hu) hv,he _ _ h0 hv,
    ← mul_assoc (P B)⁻¹ (P B),ENNReal.inv_mul_cancel hp (measure_ne_top P B),one_mul,mul_assoc]

theorem conditioned_law (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)
    {E : Type*} [MeasurableSpace E] {X : Ω → E} (hm : Measurable X)
    (hi : Indep (F 0) (MeasurableSpace.comap X inferInstance) P) :
    (conditioned hB hp).map (fun ω => X ω.val) = P.map X := by
  rw [conditioned_map hB hp hm]
  ext T hT
  rw [Measure.map_apply hm hT,Measure.map_apply hm hT,cond_apply (F.le 0 _ hB),
    (Indep_iff _ _ _).mp hi _ _ hB ⟨T,hT,rfl⟩,← mul_assoc,
    ENNReal.inv_mul_cancel hp (measure_ne_top P B),one_mul]

end Unified.Shift
