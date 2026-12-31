import STV8Growth

/-! Work on the ambient usual filtration itself. The unrestricted mass
needs the true martingale property only up to two. The killed mass need
only be a right-continuous supermartingale through the observation time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {M B : ℝ≥0 → Ω → ℝ} {u : ℝ≥0}

def stop (u : ℝ≥0) (M : ℝ≥0 → Ω → ℝ) := fun t : ℝ≥0 => M (min t u)

structure MartingaleTo (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (M : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : Prop where
  adapted : ∀ t ≤ u, StronglyMeasurable[F t] (M t)
  integrable : ∀ t ≤ u, Integrable (M t) P
  conditional : ∀ i j, i ≤ j → j ≤ u → P[M j | F i] =ᵐ[P] M i

structure SuperTo (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : Prop where
  adapted : ∀ t ≤ u, StronglyMeasurable[F t] (B t)
  integrable : ∀ t ≤ u, Integrable (B t) P
  conditional : ∀ i j, i ≤ j → j ≤ u → P[B j | F i] ≤ᵐ[P] B i

omit m in
theorem stop_value (M : ℝ≥0 → Ω → ℝ) {t u : ℝ≥0} (ht : t ≤ u) : stop u M t = M t :=
  congrArg M (min_eq_left ht)

omit m in
theorem stop_tube {r v : ℝ≥0} (hu : r ≤ u) (hv : r ≤ v)
    (f : ℝ≥0 → ℝ) (R : ℝ) :
    tube (stop u B) (stop v M) f R r = tube B M f R r := by
  ext w
  constructor <;> intro h t ht <;> specialize h t ht <;>
    simpa only [stop_value B (ht.trans hu),stop_value M (ht.trans hv)] using h

theorem stop_rc {r : ℝ≥0} (hu : r ≤ u) (h : RC P B r) : RC P (stop u B) r := by
  filter_upwards [h] with w hw
  intro t ht
  have he : min t u = t := min_eq_left (ht.le.trans hu)
  have hm : MapsTo (fun v => min v u) (Ici t) (Ici t) :=
    fun _ h' => le_min h' (ht.le.trans hu)
  have hc : ContinuousWithinAt (fun v => min v u) (Ici t) t :=
    (continuous_id.min continuous_const).continuousWithinAt
  have hd : ContinuousWithinAt (fun v => B v w) (Ici t) (min t u) := he.symm ▸ hw t ht
  exact hd.comp (f := fun v => min v u) hc hm

variable [IsProbabilityMeasure P]

theorem MartingaleTo.stopped (h : MartingaleTo P F M u) : Martingale (stop u M) F P where
  stronglyAdapted t := (h.adapted _ (min_le_right t u)).mono (F.mono (min_le_left t u))
  condExp_ae_eq {i j} hij := by
    by_cases hi : i ≤ u
    · rw [stop_value M hi]
      exact h.conditional _ _ (le_min hij hi) (min_le_right _ _)
    · have hl := le_of_not_ge hi
      unfold stop
      rw [min_eq_right hl,min_eq_right (hl.trans hij),
        condExp_of_stronglyMeasurable (F.le i) ((h.adapted u le_rfl).mono (F.mono hl))
          (h.integrable u le_rfl)]

theorem SuperTo.stopped (h : SuperTo P F B u) : Supermartingale (stop u B) F P where
  stronglyAdapted t := (h.adapted _ (min_le_right t u)).mono (F.mono (min_le_left t u))
  integrable t := h.integrable _ (min_le_right t u)
  condExp_ae_le {i j} hij := by
    by_cases hi : i ≤ u
    · rw [stop_value B hi]
      exact h.conditional _ _ (le_min hij hi) (min_le_right _ _)
    · have hl := le_of_not_ge hi
      unfold stop
      rw [min_eq_right hl,min_eq_right (hl.trans hij),
        condExp_of_stronglyMeasurable (F.le i) ((h.adapted u le_rfl).mono (F.mono hl))
          (h.integrable u le_rfl)]

omit [IsProbabilityMeasure P] in
theorem martingale_to (h : Martingale M F P) (u : ℝ≥0) : MartingaleTo P F M u :=
  ⟨fun _ _ => h.stronglyAdapted _,fun _ _ => h.integrable _,fun _ _ hij _ => h.condExp_ae_eq hij⟩

omit [IsProbabilityMeasure P] in
theorem super_to (h : Supermartingale B F P) (u : ℝ≥0) : SuperTo P F B u :=
  ⟨fun _ _ => h.stronglyAdapted _,fun _ _ => h.integrable _,fun _ _ hij _ => h.condExp_ae_le hij⟩

end DS5.Success.V8

