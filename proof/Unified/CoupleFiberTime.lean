import Unified.CoupleFiber
import Unified.CoupleUsual

/-! The usual joint filtration for two distinct filtered spaces. Future
independence on the first coordinate only needs the projection property
on raw past events. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple.Fiber

variable {Ω Δ Γ E : Type*}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [c : MeasurableSpace Γ]
    [n : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ} {R : Measure Γ}
    {X : Γ → Ω} {Y : Γ → Δ} {L : Ω → E} {K : Δ → E}
    (j : Fiber P Q R L K X Y)

abbrev raw (_j : Fiber P Q R L K X Y) (F : Filtration ℝ≥0 m)
    (G : Filtration ℝ≥0 d) (t : ℝ≥0) : MeasurableSpace Γ :=
  (F t).comap X ⊔ (G t).comap Y

variable [R.IsComplete]

def augmented (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 d) : Filtration ℝ≥0 c where
  seq t := augment R (j.raw F G t)
  mono' := by
    rintro s t hst S ⟨T,hT,he⟩
    have hm : j.raw F G s ≤ j.raw F G t :=
      sup_le_sup (MeasurableSpace.comap_mono (F.mono hst)) (MeasurableSpace.comap_mono (G.mono hst))
    exact ⟨T,hm _ hT,he⟩
  le' t := augment_le (sup_le ((MeasurableSpace.comap_mono (F.le t)).trans j.left.measurable.comap_le)
    ((MeasurableSpace.comap_mono (G.le t)).trans j.right.measurable.comap_le))

abbrev joint (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 d) := (j.augmented F G).rightCont

instance complete (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 d) :
    (j.joint F G).IsComplete R := by
  constructor
  intro S hS t
  apply (j.augmented F G).le_rightCont t
  refine ⟨∅,@MeasurableSet.empty _ (j.raw F G t),?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with z hz
  exact iff_of_false hz (notMem_empty _)

theorem raw_le_joint (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 d) (t : ℝ≥0) :
    j.raw F G t ≤ j.joint F G t := by
  intro S hS
  exact (j.augmented F G).le_rightCont t S ⟨S,hS,.refl _ _⟩

theorem left_past (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 d) (t : ℝ≥0) :
    @Measurable Γ Ω (j.joint F G t) (F t) X :=
  measurable_iff_comap_le.mpr (le_sup_left.trans (j.raw_le_joint F G t))

theorem right_past (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 d) (t : ℝ≥0) :
    @Measurable Γ Δ (j.joint F G t) (G t) Y :=
  measurable_iff_comap_le.mpr (le_sup_right.trans (j.raw_le_joint F G t))

variable {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d}
    [F.IsComplete P] [F.IsRightContinuous] {V : ℝ≥0 → MeasurableSpace Ω}

theorem visible_joint (hv : ∀ t S, MeasurableSet[j.raw F G t] S → Visible R X (F t) S)
    {t : ℝ≥0} {S : Set Γ} (hs : MeasurableSet[j.joint F G t] S) : Visible R X (F t) S := by
  refine visible_rightCont j.left (J:=j.augmented F G) ?_ hs
  rintro r U ⟨T,hT,he⟩
  exact ⟨T,hv r T hT,he⟩

theorem indep [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hu : ∀ t, V t ≤ m) (hi : ∀ t, Indep (F t) (V t) P)
    (hv : ∀ t S, MeasurableSet[j.raw F G t] S → Visible R X (F t) S)
    (t : ℝ≥0) : Indep (j.joint F G t) ((V t).comap X) R :=
  indep_of_visible j.left (J:=j.joint F G) hu hi t fun _ => j.visible_joint hv

example (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 d) : (j.joint F G).IsRightContinuous :=
  inferInstance

end Unified.Couple.Fiber
#print axioms Unified.Couple.Fiber.left_past
#print axioms Unified.Couple.Fiber.right_past
#print axioms Unified.Couple.Fiber.complete
#print axioms Unified.Couple.Fiber.indep
#print axioms Unified.Couple.Joining.indep
