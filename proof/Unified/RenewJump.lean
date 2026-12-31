import Unified.RenewPRM
import Unified.RenewLaw
import Unified.RenewGrid

/-! Strong Markov translation of the marked Poisson driver at finite stopping times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index}
    [F.IsComplete P]
    (D : MarkedPRM a P F)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

include hτ

theorem random_factor {ι : Type*} (A : ι → Window a) {s : ℝ≥0}
    (h : ∀ r i, ∀ p ∈ (window r (A i)).carrier, r+s < p.1)
    {B : Set Ω} (hB : MeasurableSet[filtration hτ s] B) {S : Set (ι → ℕ)} (hS : MeasurableSet S) :
    P (B ∩ profile (shiftCount D τ) A ⁻¹' S) =
      P B * P (profile D.count A ⁻¹' S) := by
  refine profile_law (X := fun n i => stoppedCount D (up τ n) (A i))
    (Y := fun i => shiftCount D τ (A i)) (Z := fun i => D.count (A i))
    (fun n i => count_meas D (up_stop hτ n) (up_count τ n) (A i))
    (fun i => shiftCount_meas D hτ (A i)) (fun i => D.measurable (A i))
    (fun i => stoppedCount_tendsto D hτ (up_stop hτ) (up_count τ) (up_limit τ) (A i))
    (B := B) ((filtration hτ).le s _ hB) ?_ S hS
  exact fun n _ hs => factor D (up_stop hτ n) (up_count τ n) A h (up_le_filtration hτ n s _ hB) hs

theorem random_law {ι : Type*} (A : ι → Window a) {S : Set (ι → ℕ)} (hS : MeasurableSet S) :
    P (profile (shiftCount D τ) A ⁻¹' S) = P (profile D.count A ⁻¹' S) := by
  have he := random_factor D hτ A (s:=0)
    (fun r i => by simpa using window_after r (A i)) (B:=univ) MeasurableSet.univ hS
  simpa only [univ_inter, measure_univ, one_mul] using he

theorem random_map (A : Window a) : P.map (shiftCount D τ A) = P.map (D.count A) := by
  ext S hS
  rw [Measure.map_apply (shiftCount_meas D hτ A) hS,Measure.map_apply (D.measurable A) hS]
  exact random_law D hτ (fun _ : Unit => A) (measurable_pi_apply () hS)

theorem random_disjoint {n : ℕ} (A : Fin n → Window a)
    (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => shiftCount D τ (A i)) P := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (shiftCount_meas D hτ (A i)).aemeasurable)).mpr
  simp only [random_map D hτ]
  rw [← (D.disjoint n A hd).map_fun_eq_pi_map (fun i => (D.measurable (A i)).aemeasurable)]
  ext S hS
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => shiftCount_meas D hτ (A i)) hS,
    Measure.map_apply (measurable_pi_iff.mpr fun i => D.measurable (A i)) hS]
  exact random_law D hτ A hS

theorem random_future (s : ℝ≥0) :
    Indep (filtration hτ s) (futureCounts (shiftCount D τ) s) P := by
  rw [future_profile,Indep_iff]
  intro B V hB hV
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  rw [random_law D hτ _ hS]
  refine random_factor D hτ _ ?_ hB hS
  rintro r i _ ⟨p,hp,rfl⟩
  exact add_lt_add_right (i.property _ hp.1) _

variable [F.IsRightContinuous]

/-- Counts are computed directly from the translated measure, with the
stopping instant excluded. No bound on the finite stopping time is needed. -/
def randomPRM (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    MarkedPRM a P (filtration hτ) where
  N ω := shiftedMeasure D (τ ω) ω
  eval _ hB := shifted_eval_meas D hτ hB
  count := shiftCount D τ
  measurable := shiftCount_meas D hτ
  version := shiftCount_version D hτ (up_stop hτ) (up_count τ) (up_limit τ)
  law A := (random_map D hτ A).trans (D.law A)
  disjoint _ A hd := random_disjoint D hτ A hd
  past s A h := past_limit hτ s
    (fun n => (stoppedPRM D (up_stop hτ n) (up_count τ n)).past s A h)
    (stoppedCount_tendsto D hτ (up_stop hτ) (up_count τ) (up_limit τ) A)
  future := random_future D hτ

/-- At the restart, even the full profile, including windows meeting the
origin, is independent of the information available at the stopping time. -/
theorem random_initial :
    Indep hτ.measurableSpace (MeasurableSpace.comap
      (profile (randomPRM D hτ).count id) inferInstance) P := by
  rw [← zero hτ,Indep_iff]
  intro B V hB hV
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  change P (B ∩ profile (shiftCount D τ) id ⁻¹' S) =
    P B * P (profile (shiftCount D τ) id ⁻¹' S)
  rw [random_law D hτ _ hS]
  exact random_factor D hτ id (s:=0) (fun r i => by simpa using window_after r i) hB hS

end Unified.Shift
#print axioms Unified.Shift.random_factor
#print axioms Unified.Shift.random_law
#print axioms Unified.Shift.random_future
#print axioms Unified.Shift.randomPRM
#print axioms Unified.Shift.random_initial
