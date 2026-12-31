import Unified.Theory14.SourceSites
import Unified.Theory14.EventLayer

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open Unified.Theory14.Events
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

variable {Ω : Type} {D : Finset ℤ}

/-- The marked box used to enumerate a layer has exactly the same
observations on the full driver and on its positive restriction. -/
theorem same_candidates (N : ℤ → Ω → Measure Raw) (i : ℤ) (ω : Ω) (b : ℝ) :
    Events.read (positive N i ω) (Events.box b) = Events.read (N i ω) (Events.box b) := by
  classical
  apply congrArg Events.decode
  funext U
  have hs : U.val ∩ Events.box b ⊆ positiveAxis :=
    fun _ hp => ⟨mem_univ _,mem_univ _,hp.2.1⟩
  rw [positive,Measure.restrict_apply
    ((TopologicalSpace.isOpen_of_mem_countableBasis U.property).measurableSet.inter (box_meas b)),
    inter_eq_self_of_subset_left hs]

theorem same_list (N : ℤ → Ω → Measure Raw) (i : ℤ) (b : ℝ) (q : ℝ≥0 × Ω → ℝ) :
    acceptedList (positive N i) b q = acceptedList (N i) b q := by
  funext ω
  rw [acceptedList,acceptedList,same_candidates]

theorem same_count (N : ℤ → Ω → Measure Raw) (i : ℤ) (ω : Ω) (q : ℝ≥0 × Ω → ℝ) :
    positive N i ω (accept q ω) = N i ω (accept q ω) := by
  have hs : accept q ω ⊆ positiveAxis := fun _ hp => ⟨mem_univ _,mem_univ _,hp.1⟩
  rw [positive,Measure.restrict_apply' axis_meas,inter_eq_self_of_subset_left hs]

theorem same_jump (N : ℤ → Ω → Measure Raw) (i : ℤ) (ω : Ω) (q : ℝ≥0 × Ω → ℝ) :
    rawJump (positive N i) q ω = rawJump (N i) q ω := by
  unfold rawJump positive
  rw [← lintegral_indicator axis_meas]
  apply lintegral_congr
  intro p
  by_cases hp : 0 < p.2.2
  · exact indicator_of_mem (show p ∈ positiveAxis from ⟨mem_univ _,mem_univ _,hp⟩) _
  · simp [positiveAxis,hp]

/-- Finitely many sites with finite lists have finitely many accepted
points, without a separate localization or a compensator argument. -/
theorem finite_of_lists {L : Model D} {τ : Ω → WithTop ℝ≥0} {u : ℝ≥0 × Ω → ℤ → ℝ}
    {N : ℤ → Ω → Measure Raw} {ω : Ω} (W : ↥D → List Point)
    (hw : ∀ i : ↥D, ∀ p, p ∈ W i ↔ (i.val,p) ∈ arrivals L N τ u ω) :
    (arrivals L N τ u ω).Finite := by
  let S (i : ↥D) := Prod.mk i.val '' {p | p ∈ W i}
  have h : (⋃ i, S i).Finite := finite_iUnion fun i =>
    (W i).finite_toSet.image (Prod.mk i.val)
  apply h.subset
  intro p hp
  exact mem_iUnion.mpr ⟨⟨p.1,hp.1⟩,p.2,(hw _ _).mpr hp,rfl⟩

variable (L : Model D) (T : ℝ≥0) {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Space D))}
    {b : ℝ}

/-- Actual full-axis noise, on the uncompleted product space. No
independence of screened increments is asserted. The conclusion holds
for any supplied filtration making the stopped rates predictable. -/
theorem source_layer (τ : Space D → WithTop ℝ≥0) (u : ℝ≥0 × Space D → ℤ → ℝ)
    (hq : ∀ i ∈ D, Measurable[F.predictable] (threshold L τ u i))
    (hb : ∀ i ∈ D, ∀ x, threshold L τ u i x ≤ b) :
    ∃ W : ↥D → Space D → List Point, (∀ i, Measurable (W i)) ∧
    ∀ᵐ ω ∂law D (fullIntensity L T), (arrivals L (noise D) τ u ω).Finite ∧
      InjOn time (points D (positive (noise D)) ω) ∧
      ∀ i : ↥D, Ordered (W i ω) ∧
        (∀ p, p ∈ W i ω ↔ (i.val,p) ∈ arrivals L (noise D) τ u ω) ∧
        noise D i.val ω (accept (threshold L τ u i.val) ω) = ((W i ω).length : ℝ≥0∞) ∧
        (rawJump (noise D i.val) (threshold L τ u i.val) ω).toReal / L.l =
          ((W i ω).map (fun p => p.2.1)).sum / L.l := by
  obtain ⟨W,hm,hw⟩ := layer (restricted L T) τ u hq hb
  refine ⟨W,hm,?_⟩
  filter_upwards [hw] with ω h
  simp only [arrivals_positive,same_count,same_jump] at h
  exact ⟨finite_of_lists (fun i => W i ω) (fun i => (h.2 i).2.1),h⟩

end Unified.Theory14.Source
