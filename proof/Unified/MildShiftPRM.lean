import Unified.MildShift
import Unified.PoissonBudget

/-! Translation of the original marked Poisson random measure. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index}

def translate (r : ℝ≥0) (p : Point) : Point := (r + p.1,p.2)

theorem translate_embed (r : ℝ≥0) : MeasurableEmbedding (translate r) := by
  apply Continuous.measurableEmbedding (by unfold translate; fun_prop)
  rintro ⟨s,y⟩ ⟨t,x⟩ h
  simpa [translate] using h

theorem intensity_translate (a : Index) (r : ℝ≥0) {A : Set Point} (hA : MeasurableSet A) :
    intensity a (translate r '' A) = intensity a A := by
  have : SigmaFinite ((volume : Measure ℝ).comap NNReal.toReal) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  rw [intensity, Measure.prod_apply_symm ((translate_embed r).measurableSet_image.mpr hA),
    Measure.prod_apply_symm hA]
  apply lintegral_congr
  intro y
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [he.comap_apply, he.comap_apply]
  have heq : NNReal.toReal '' ((fun x => (x,y)) ⁻¹' (translate r '' A)) =
      ((r:ℝ) + ·) '' (NNReal.toReal '' ((fun x => (x,y)) ⁻¹' A)) := by
    ext x
    constructor
    · rintro ⟨s,⟨⟨t,z⟩,ht,he⟩,rfl⟩
      simp only [translate,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
      exact ⟨_,⟨(s,y),hs,rfl⟩,rfl⟩
  rw [heq,image_add_left,measure_preimage_add]

def pushed (r : ℝ≥0) (A : Set Point) :=
  translate r '' (A ∩ {p : Point | 0 < p.1})

theorem pushed_meas (r : ℝ≥0) {A : Set Point} (hA : MeasurableSet A) :
    MeasurableSet (pushed r A) :=
  (translate_embed r).measurableSet_image.mpr
    (hA.inter (measurableSet_lt measurable_const measurable_fst))

theorem pushed_intensity (a : Index) (r : ℝ≥0) {A : Set Point} (hA : MeasurableSet A) :
    intensity a (pushed r A) = intensity a A := by
  rw [pushed,intensity_translate a r (hA.inter (measurableSet_lt measurable_const measurable_fst))]
  apply measure_congr
  filter_upwards [no_fixed_time a 0] with p hp
  simp [lt_of_le_of_ne (show 0 ≤ p.1 from bot_le) hp.symm]

def window (r : ℝ≥0) (A : Window a) : Window a where
  carrier := pushed r A.carrier
  measurable := pushed_meas r A.measurable
  finite := by rw [pushed_intensity a r A.measurable]; exact A.finite

theorem window_intensity (r : ℝ≥0) (A : Window a) :
    intensity a (window r A).carrier = intensity a A.carrier :=
  pushed_intensity a r A.measurable

theorem window_after (r : ℝ≥0) (A : Window a) : ∀ p ∈ (window r A).carrier, r < p.1 := by
  rintro _ ⟨p,hp,rfl⟩
  exact lt_add_of_pos_right _ hp.2

theorem window_disjoint (r : ℝ≥0) {A B : Window a} (h : Disjoint A.carrier B.carrier) :
    Disjoint (window r A).carrier (window r B).carrier :=
  (h.mono inter_subset_left inter_subset_left).image
    (translate_embed r).injective.injOn (subset_univ _) (subset_univ _)

variable (D : MarkedPRM a P F)

def shiftedMeasure (r : ℝ≥0) (ω : Ω) : Measure Point :=
  ((D.N ω).comap (translate r)).restrict {p : Point | 0 < p.1}

theorem shiftedMeasure_eval (r : ℝ≥0) (ω : Ω) {A : Set Point} (hA : MeasurableSet A) :
    shiftedMeasure D r ω A = D.N ω (pushed r A) := by
  rw [shiftedMeasure, Measure.restrict_apply hA,(translate_embed r).comap_apply]
  rfl

def prm (r : ℝ≥0) : MarkedPRM a P
    (filtration (τ := fun _ => r) (isStoppingTime_const F r)) where
  N := shiftedMeasure D r
  eval A hA := by
    simp only [shiftedMeasure_eval D r _ hA]
    exact D.eval _ (pushed_meas r hA)
  count A := D.count (window r A)
  measurable A := D.measurable _
  version A := by
    simp only [shiftedMeasure_eval D r _ A.measurable]
    exact D.version (window r A)
  law A := by rw [D.law,window_intensity]
  disjoint n A h := D.disjoint n (fun i => window r (A i))
    (fun _ _ hij => window_disjoint r (h hij))
  past s A h := by
    rw [const]
    apply D.past
    rintro _ ⟨p,hp,rfl⟩
    exact add_le_add_right (h _ hp.1) _
  future s := by
    rw [const]
    refine indep_of_indep_of_le (D.future (r+s)) le_rfl (iSup_le fun A => ?_)
    have hx : ∀ p ∈ (window r A.val).carrier, r+s < p.1 := by
      rintro _ ⟨p,hp,rfl⟩
      exact add_lt_add_right (A.property _ hp.1) _
    exact le_iSup (fun B : {B : Window a // ∀ p ∈ B.carrier, r+s < p.1} =>
      MeasurableSpace.comap (D.count B.val) inferInstance) ⟨_,hx⟩

end Unified.Shift
#print axioms Unified.Shift.intensity_translate
#print axioms Unified.Shift.pushed_intensity
#print axioms Unified.Shift.prm
