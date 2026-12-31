import Unified.Theory14.UsualSource

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open Unified.Theory14.Events
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source.Lift

variable {Ω : Type} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    [Q.IsComplete] {D : Finset ℤ} {Y : Ω → Space D} {L : Model D} {T : ℝ≥0}
    (hy : MeasurePreserving Y Q (law D (fullIntensity L T)))
    {q : ℝ≥0 × Ω → ℝ} {b : ℝ}
    {v : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞}

def reward (q : ℝ≥0 × Ω → ℝ) (v : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞) : Test Ω :=
  fun p => if 0 < p.2.2 ∧ p.2.2 ≤ q p.1 then v (p.1,p.2.1) else 0

omit [IsProbabilityMeasure Q] in
theorem reward_pred (hq : Measurable[(usual Q (recorded hy.measurable)).predictable] q)
    (hv : Measurable[(usual Q (recorded hy.measurable)).predictable.prod inferInstance] v) :
    Measurable[(usual Q (recorded hy.measurable)).predictable.prod inferInstance] (reward q v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (usual Q (recorded hy.measurable)).predictable
  have ha : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.2) := measurable_snd.snd
  exact Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) ha).inter
    (measurableSet_le ha (hq.comp measurable_fst)))
    (hv.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_const

omit m in
theorem reward_axis (q : ℝ≥0 × Ω → ℝ) (v : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞)
    (x : ℝ≥0 × Ω) (z : ℝ) :
    (∫⁻ a, reward q v (x,z,a)) = v (x,z) * ENNReal.ofReal (q x) := by
  have e : (fun a => reward q v (x,z,a)) =
      (Ioc 0 (q x)).indicator (fun _ => v (x,z)) := by
    funext a
    by_cases h : 0 < a ∧ a ≤ q x <;> simp [reward,indicator,mem_Ioc,h]
  rw [e,lintegral_indicator measurableSet_Ioc,setLIntegral_const,Real.volume_Ioc,sub_zero]

/-- A bounded predictable acceptance rate only limits the a-coordinate.
The reward can depend on the past and on z, with no bound on overshoot. -/
theorem list_compensation (i : ↥D) (hq : Measurable[(usual Q (recorded hy.measurable)).predictable] q)
    (hb : ∀ x, q x ≤ b) (hv : Measurable[(usual Q (recorded hy.measurable)).predictable.prod inferInstance] v) :
    (∫⁻ ω, ((acceptedList (driver Y i.val) b q ω).map (fun p => v ((p.1,ω),p.2.1))).sum
      ∂Q) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, v ((s,ω),z) * ENNReal.ofReal (q (s,ω))
        ∂K L ∂dt T ∂Q := by
  have h := (full_compensation hy i i.property _ (reward_pred hy hq hv)).2
  simp_rw [reward_axis] at h
  refine Eq.trans (lintegral_congr_ae ?_) h
  filter_upwards [accepted_records (axis_pull hy).toSite i hb] with ω hw
  rw [← same_list (driver Y) i.val b q,← hw.lintegral]
  have hs : accept q ω ⊆ positiveAxis := fun _ hp => ⟨mem_univ _,mem_univ _,hp.1⟩
  rw [positive,Measure.restrict_restrict (accept_section hq ω),inter_eq_self_of_subset_left hs,
    ← lintegral_indicator (accept_section hq ω)]
  apply lintegral_congr
  intro p
  by_cases hp : 0 < p.2.2 ∧ p.2.2 ≤ q (p.1,ω) <;> simp [reward,indicator,accept,hp]

theorem mark_compensation (i : ↥D) (hq : Measurable[(usual Q (recorded hy.measurable)).predictable] q)
    (hb : ∀ x, q x ≤ b) :
    (∫⁻ ω, ((acceptedList (driver Y i.val) b q ω).map (fun p => ENNReal.ofReal p.2.1)).sum
      ∂Q) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, ENNReal.ofReal z * ENNReal.ofReal (q (s,ω))
        ∂K L ∂dt T ∂Q := by
  apply list_compensation hy i hq hb (v := fun p => ENNReal.ofReal p.2)
  let : MeasurableSpace (ℝ≥0 × Ω) := (usual Q (recorded hy.measurable)).predictable
  exact measurable_snd.ennreal_ofReal

end Unified.Theory14.Source.Lift
