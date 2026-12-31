import Unified.Theory07.SwitchBoundary

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {Q : Measure PathR} [IsProbabilityMeasure Q]

variable {u K q x : ℝ} {J i n : ℕ}


def iterateOne (R : Leg → ℝ → Measure ℝ) : List Leg → ℝ → ℝ
  | [], _ => 1
  | b::l,x => ∫ y, iterateOne R l y ∂R b x

theorem iterate_eq (h : IsBrownianReal coord Q) (l : List Leg) :
    iterateOne (row Q) l = fun x => (weight Q l x).toReal := by
  induction l with
  | nil => funext x; simp [iterateOne,weight,through]
  | cons b l ih =>
    funext x
    rw [iterateOne,ih,weight_split h]
    exact integral_toReal (weight_meas (Q := Q) l).aemeasurable
      (Eventually.of_forall fun x => measure_lt_top Q _)

theorem iterate_meas (h : IsBrownianReal coord Q) (l : List Leg) :
    Measurable (iterateOne (row Q) l) := by
  rw [iterate_eq h]
  exact (weight_meas l).ennreal_toReal

theorem iterate_mem (h : IsBrownianReal coord Q) (l : List Leg) (x : ℝ) :
    iterateOne (row Q) l x ∈ Icc (0 : ℝ) 1 := by
  rw [iterate_eq h]
  exact ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one⟩

omit [IsProbabilityMeasure P] in
theorem survival_compose (h : IsBrownianReal W P) (g : IsBrownianReal coord Q)
    (J : ℕ) (u K q : ℝ) :
    survival W P J u K q = iterateOne (row Q) (plan J u K q J) := by
  funext x
  rw [iterate_eq g]
  unfold survival
  rw [measureReal_def,measure_congr (stage_equiv h J u K q x)]
  have hm : MeasurableSet {w | through (plan J u K q J) x w} :=
    measurable_prodMk_left (through_meas _)
  exact congrArg ENNReal.toReal ((path_law h g).measure_eq
    (p := through (plan J u K q J) x) hm)

omit [IsProbabilityMeasure P] in
theorem frozen_compose (h : IsBrownianReal W P) (g : IsBrownianReal coord Q)
    (J : ℕ) (u K q x : ℝ) :
    P.real (halfFailure (fun _ => x) W J u K q)ᶜ =
      iterateOne (row Q) (plan J u K q J) x := by
  rw [← survival_compose h g,measureReal_def,measure_congr (terminal_ae h J u K q x)]
  rfl

theorem survival_wiener (h : IsBrownianReal W P) (J : ℕ) (u K q : ℝ) :
    survival W P J u K q = iterateOne (row (wiener W P)) (plan J u K q J) := by
  have := wiener_prob h
  exact survival_compose h (wiener_coord h) J u K q

theorem zero_duration (h : IsBrownianReal coord Q) (r x : ℝ) (l : List Leg) :
    iterateOne (row Q) (⟨0,r⟩ :: l) x =
      (Ioo (-r) r).indicator (iterateOne (row Q) l) x := by
  rw [iterate_eq h]
  have he : {w | through (⟨0,r⟩ :: l) x w} =ᵐ[Q]
      {w | x ∈ Ioo (-r) r ∧ through l x w} := by
    filter_upwards [h.eval_zero_ae_eq_zero] with w hw
    change w 0 = 0 at hw
    have hf : future 0 w = w := by ext t; simp [future,hw]
    simp [through,alive,nonpos_iff_eq_zero,hw,hf,abs_lt]
  change (Q {w | through (⟨0,r⟩ :: l) x w}).toReal = _
  rw [measure_congr he,iterate_eq h]
  by_cases hx : x ∈ Ioo (-r) r
  · rw [indicator_of_mem hx]
    simp [hx,weight]
  · rw [indicator_of_notMem hx]
    simp [hx]

#print axioms iterate_eq
#print axioms iterate_meas
#print axioms iterate_mem
#print axioms survival_compose
#print axioms frozen_compose
#print axioms survival_wiener
#print axioms zero_duration
end Unified.Theory07.Killing
