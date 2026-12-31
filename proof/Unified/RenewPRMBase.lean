import Unified.PoissonCount
import Unified.MildShiftPRMStops
import Unified.PoissonUnit
import Unified.PoissonVoid

/-! Shifted windows are predictable after a finite stopping time. The
compensator formula extends from finite deterministic boxes by exhaustion. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal symmDiff
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index}
    (D : MarkedPRM a P F) {τ σ : Ω → ℝ≥0}

def lifted (τ : Ω → ℝ≥0) (B : Set Point) : Set (Ω × Point) :=
  {z | z.2 ∈ pushed (τ z.1) B}

theorem elapsed_pred (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[F.predictable] (fun z : ℝ≥0 × Ω ↦ z.1 - τ z.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  apply measurable_of_Ioi
  intro c
  have ht := SheTheorem.predictable_stochasticInterval (stopping hτ c)
  have hp : MeasurableSet {z : ℝ≥0 × Ω | 0 < z.1} :=
    (SheTheorem.Picard.predictable_time (F := F)) (show MeasurableSet (Ioi (0:ℝ≥0)) from measurableSet_Ioi)
  convert hp.diff ht using 1
  ext z
  simp only [mem_preimage,mem_Ioi,lt_tsub_iff_right,Set.mem_sdiff,mem_ofPred_eq,
    WithTop.coe_le_coe,not_and,not_le]
  rw [add_comm]
  exact ⟨fun h ↦ ⟨lt_of_le_of_lt bot_le h,fun _ ↦ h⟩,fun h ↦ h.2 h.1⟩

theorem pushed_iff (r : ℝ≥0) (B : Set Point) (p : Point) :
    p ∈ pushed r B ↔ 0 < p.1 - r ∧ (p.1-r,p.2) ∈ B := by
  constructor
  · rintro ⟨q,⟨hq,hp⟩,rfl⟩
    simpa [translate] using And.intro (show 0 < q.1 from hp) hq
  · rintro ⟨hp,hq⟩
    exact ⟨_,⟨hq,hp⟩,by simp [translate,add_tsub_cancel_of_le (tsub_pos_iff_lt.mp hp).le]⟩

def predSet (F : Filtration ℝ≥0 m) (E : Set (Ω × Point)) : Prop :=
  MeasurableSet[F.predictable.prod inferInstance]
    {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ E}

theorem lift_pred (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {B : Set Point} (hB : MeasurableSet B) : predSet F (lifted τ B) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let e := fun p : (ℝ≥0 × Ω) × ℝ × ℝ ↦ p.1.1 - τ p.1.2
  have he : Measurable e := (elapsed_pred hτ).comp measurable_fst
  unfold predSet
  simp only [lifted,mem_ofPred_eq,pushed_iff]
  exact (measurableSet_lt (measurable_const (a := (0:ℝ≥0))) he).inter ((he.prodMk measurable_snd) hB)

variable {E : Set (Ω × Point)}

theorem predSet.ind (h : predSet F E) :
    MarkedPredictable F (E.indicator fun _ ↦ (1:ℝ)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold MarkedPredictable
  convert Measurable.indicator (measurable_const (a := (1:ℝ))) h using 1
  ext p
  rfl

theorem predSet.meas (h : predSet F E) : MeasurableSet E := by
  have he : E = (E.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {1} := by
    ext p
    by_cases hp : p ∈ E <;> simp [hp]
  rw [he]
  exact h.ind.measurable (measurableSet_singleton _)

theorem predSet.symm {V : Set (Ω × Point)} (h : predSet F E) (k : predSet F V) :
    predSet F (E ∆ V) := MeasurableSet.symmDiff h k

theorem count_lift (h : predSet F E) :
    AEMeasurable (fun ω ↦ D.N ω (Prod.mk ω ⁻¹' E)) P ∧
    (∫⁻ ω, D.N ω (Prod.mk ω ⁻¹' E) ∂P) = (P.prod (intensity a)) E := by
  let U (n : ℕ) := E ∩ (univ ×ˢ (exhaustion a n).carrier)
  have hu : Monotone U := fun _ _ hnm ↦ inter_subset_inter_right _
    (prod_mono Subset.rfl (monotone_spanningSets _ hnm))
  have he : ⋃ n, U n = E := by
    apply Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    intro p hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets (intensity a) n by simp)
    exact mem_iUnion.mpr ⟨n,hp,trivial,hn⟩
  let X (n : ℕ) (ω : Ω) := D.N ω (Prod.mk ω ⁻¹' U n)
  have hm (n) : AEMeasurable (X n) P :=
    D.predictable_count_aemeasurable (exhaustion a n) inter_subset_right (predictable_window h.ind _)
  have hx (ω : Ω) : D.N ω (Prod.mk ω ⁻¹' E) = ⨆ n, X n ω := by
    rw [← he, preimage_iUnion]
    exact Monotone.measure_iUnion (fun _ _ hnm ↦ preimage_mono (hu hnm))
  simp_rw [hx]
  refine ⟨AEMeasurable.iSup hm,?_⟩
  rw [lintegral_iSup' hm (ae_of_all _ fun ω _ _ hnm ↦ measure_mono (preimage_mono (hu hnm)))]
  have hi (n) : (∫⁻ ω, X n ω ∂P) = (P.prod (intensity a)) (U n) :=
    D.predictable_count_lintegral (exhaustion a n) inter_subset_right (predictable_window h.ind _)
  simp_rw [hi]
  rw [← hu.measure_iUnion, he]

def shiftCount (τ : Ω → ℝ≥0) (A : Window a) (ω : Ω) :=
  ⌊(shiftedMeasure D (τ ω) ω A.carrier).toReal⌋₊

theorem shifted_eval_ae (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {B : Set Point} (hB : MeasurableSet B) :
    AEMeasurable (fun ω ↦ shiftedMeasure D (τ ω) ω B) P := by
  simp_rw [shiftedMeasure_eval D _ _ hB]
  exact (count_lift D (lift_pred hτ hB)).1

variable [F.IsComplete P]

theorem shifted_eval_meas (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {B : Set Point} (hB : MeasurableSet B) :
    Measurable (fun ω ↦ shiftedMeasure D (τ ω) ω B) := by
  let : P.IsComplete := ⟨fun _ hs ↦ F.le 0 _ (Filtration.IsComplete.measurableSet_of_null hs 0)⟩
  intro s hs
  exact ((shifted_eval_ae D hτ hB).nullMeasurable hs).measurable_of_complete

theorem shiftCount_meas (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (A : Window a) : Measurable (shiftCount D τ A) :=
  (show Monotone (fun x : ℝ ↦ ⌊x⌋₊) from fun _ _ h ↦ Nat.floor_mono h).measurable.comp
    (shifted_eval_meas D hτ A.measurable).ennreal_toReal

end Unified.Shift
