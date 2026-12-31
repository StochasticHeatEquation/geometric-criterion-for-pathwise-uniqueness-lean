import L14Increment.Counts

/-! Recover the entire marked PRM, including joint independence from
the original past. The law statements do not assume disjoint windows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}

namespace Shuffle
variable (S : Shuffle a F) (D : MarkedPRM a P F)

open Resolve
variable [F.IsComplete P] {ι : Type*}

def count (U : Window a) (ω : Ω) : ℕ := ⌊(S.measure D ω).real U.carrier⌋₊

theorem count_meas (U : Window a) : Measurable (S.count D U) :=
  (S.measurable D U.measurable).ennreal_toReal.nat_floor

theorem value_law (U : Window a) :
    P.map (fun ω => (S.measure D ω).real U.carrier) =
      P.map (fun ω => (D.count U ω : ℝ)) := by
  let A := fun _ : Unit => U
  let read := fun x : Cube Unit => -Real.log (x ()).val
  have mr : Measurable read :=
    (measurable_subtypeVal.comp (measurable_pi_apply ())).log.neg
  have e := congrArg (Measure.map read) (S.code_law D A (s:=0)
    (B:=univ) MeasurableSet.univ (Or.inl rfl))
  rw [Measure.restrict_univ,Measure.map_map mr (S.encode_meas D A),
    Measure.map_map mr ((unchanged a F).encode_meas D A)] at e
  simp only [Function.comp_def,read,encode,A,Real.log_exp,neg_neg,unchanged_measure] at e
  refine e.trans (Measure.map_congr ?_)
  filter_upwards [D.version U] with ω hw
  rw [measureReal_def,hw,ENNReal.toReal_natCast]

theorem version (U : Window a) :
    ∀ᵐ ω ∂P, S.measure D ω U.carrier = (S.count D U ω : ℝ≥0∞) := by
  have ms : Measurable (fun ω => (S.measure D ω).real U.carrier) :=
    (S.measurable D U.measurable).ennreal_toReal
  have md : Measurable (fun ω => (D.count U ω : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (D.measurable U)
  have m : MeasurableSet {x : ℝ | x = (⌊x⌋₊ : ℝ)} :=
    measurableSet_eq_fun measurable_id ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp Nat.measurable_floor)
  have h : ∀ᵐ ω ∂P, (S.measure D ω).real U.carrier = (S.count D U ω : ℝ) := by
    unfold count
    rw [← ae_map_iff ms.aemeasurable m,S.value_law D U,ae_map_iff md.aemeasurable m]
    exact ae_of_all _ fun _ => by simp
  filter_upwards [h,S.finite D U] with ω he hn
  rw [← ENNReal.ofReal_toReal hn,← measureReal_def,he,ENNReal.ofReal_natCast]

theorem count_map (U : Window a) : P.map (S.count D U) = P.map (D.count U) := by
  have e := congrArg (Measure.map (Nat.floor : ℝ → ℕ)) (S.value_law D U)
  have ms : Measurable (fun ω => (S.measure D ω).real U.carrier) :=
    (S.measurable D U.measurable).ennreal_toReal
  have md : Measurable (fun ω => (D.count U ω : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (D.measurable U)
  rw [Measure.map_map Nat.measurable_floor ms,Measure.map_map Nat.measurable_floor md] at e
  simp only [Function.comp_def,Nat.floor_natCast] at e
  exact e

theorem profile_small [Countable ι] (A : ι → Window a)
    {s : ℝ≥0} {B : Set Ω} (hB : MeasurableSet[F s] B)
    (start : s = 0 ∨ ∀ i, ∀ z ∈ (A i).carrier, s < z.1) :
    (P.restrict B).map (fun ω i => S.count D (A i) ω) =
      (P.restrict B).map (fun ω i => D.count (A i) ω) := by
  let read := fun x : Cube ι => fun i => ⌊-Real.log (x i).val⌋₊
  have mr : Measurable read := measurable_pi_iff.mpr fun i =>
    (measurable_subtypeVal.comp (measurable_pi_apply i)).log.neg.nat_floor
  have e := congrArg (Measure.map read) (S.code_law D A hB start)
  rw [Measure.map_map mr (S.encode_meas D A),
    Measure.map_map mr ((unchanged a F).encode_meas D A)] at e
  simp only [Function.comp_def,read,encode,Real.log_exp,neg_neg,unchanged_measure] at e
  refine e.trans (Measure.map_congr ?_)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun i => D.version (A i))] with ω h
  funext i
  simp only [measureReal_def,h,ENNReal.toReal_natCast,Nat.floor_natCast]

theorem profile (A : ι → Window a) {s : ℝ≥0} {B : Set Ω} (hB : MeasurableSet[F s] B)
    (start : s = 0 ∨ ∀ i, ∀ z ∈ (A i).carrier, s < z.1) :
    (P.restrict B).map (fun ω i => S.count D (A i) ω) =
      (P.restrict B).map (fun ω i => D.count (A i) ω) := by
  apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
    (P.restrict B).map (fun ω (i : J) => D.count (A i.val) ω))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (measurable_pi_iff.mpr fun _ => S.count_meas D _)]
    exact S.profile_small D (fun i : J => A i.val) hB (start.imp_right fun h i => h i.val)
  intro J
  rw [Measure.map_map (Finset.measurable_restrict J)
    (measurable_pi_iff.mpr fun _ => D.measurable _)]
  rfl

theorem profile_law (A : ι → Window a) :
    P.map (fun ω i => S.count D (A i) ω) = P.map (fun ω i => D.count (A i) ω) := by
  simpa only [Measure.restrict_univ] using
    S.profile D A (s:=0) (B:=univ) MeasurableSet.univ (Or.inl rfl)

theorem future (s : ℝ≥0) : Indep (F s) (futureCounts (S.count D) s) P := by
  rw [Indep_iff,Shift.future_profile]
  intro B H hb hh
  let A := fun i : Shift.after a s => i.val
  obtain ⟨V,hV,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hh
  have m : Measurable (Shift.profile (S.count D) A) :=
    measurable_pi_iff.mpr fun _ => S.count_meas D _
  have n : Measurable (Shift.profile D.count A) :=
    measurable_pi_iff.mpr fun _ => D.measurable _
  have h : MeasurableSet[futureCounts D.count s] (Shift.profile D.count A ⁻¹' V) := by
    rw [Shift.future_profile]
    exact ⟨V,hV,rfl⟩
  have e := congrArg (fun μ : Measure (Shift.after a s → ℕ) => μ V)
    (S.profile D A hb (Or.inr fun i => i.property))
  change (P.restrict B).map (Shift.profile (S.count D) A) V =
    (P.restrict B).map (Shift.profile D.count A) V at e
  rw [Measure.map_apply m hV,Measure.map_apply n hV,Measure.restrict_apply (m hV),
    Measure.restrict_apply (n hV),inter_comm _ B,inter_comm _ B] at e
  have u := congrArg (fun μ : Measure (Shift.after a s → ℕ) => μ V) (S.profile_law D A)
  change P.map (Shift.profile (S.count D) A) V = P.map (Shift.profile D.count A) V at u
  rw [Measure.map_apply m hV,Measure.map_apply n hV] at u
  change P (B ∩ (Shift.profile (S.count D) A ⁻¹' V)) =
    P B * P (Shift.profile (S.count D) A ⁻¹' V)
  rw [e,u]
  exact (Indep_iff _ _ _).mp (D.future s) _ _ hb h

def driver : MarkedPRM a P F where
  N := S.measure D
  eval _ h := S.measurable D h
  count := S.count D
  measurable := S.count_meas D
  version := S.version D
  law U := (S.count_map D U).trans (D.law U)
  disjoint n U h := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (S.count_meas D _).aemeasurable),
      S.profile_law D U]
    simp_rw [S.count_map D]
    exact (D.disjoint n U h).map_fun_eq_pi_map (fun i => (D.measurable _).aemeasurable)
  past t U h := by
    have hp := S.past D U t h
    let : MeasurableSpace Ω := F t
    exact hp.ennreal_toReal.nat_floor
  future := S.future D

theorem driver_eval (ω : Ω) {C : Set Point} (h : MeasurableSet C) :
    (S.driver D).N ω C = D.N ω (S.f ω ⁻¹' C) := S.eval D ω h

end Shuffle

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Shuffle.value_law
#print axioms SHEUnified.L14Increment.Shuffle.version
#print axioms SHEUnified.L14Increment.Shuffle.profile
#print axioms SHEUnified.L14Increment.Shuffle.future
#print axioms SHEUnified.L14Increment.Shuffle.driver
#print axioms SHEUnified.L14Increment.Shuffle.driver_eval
