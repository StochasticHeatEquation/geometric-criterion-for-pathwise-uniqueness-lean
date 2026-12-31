import Unified.Theory15.Observation
import Mathlib.Data.Fin.Tuple.Sort

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {τ : Ω → ℝ≥0}
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {n : ℕ} {B : Set Ω}

/-- Turn a nondecreasing list of absolute delays into successive gaps. -/
def gaps : (n : ℕ) → (Fin n → ℝ≥0) → Fin n → ℝ≥0
  | 0, _ => Fin.elim0
  | n+1, t => Fin.cons (t 0) (gaps n (fun i => t i.succ - t 0))

omit m in
theorem sample_gaps (X : Paths.Process Ω) (τ : Ω → ℝ≥0)
    (t : Fin n → ℝ≥0) (mt : Monotone t) (w : Ω) :
    sampleAfter X n (gaps n t) τ w = fun i => X (τ w + t i) w := by
  induction n generalizing τ with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have mm : Monotone (fun i : Fin n => t i.succ - t 0) :=
      fun _ _ h => tsub_le_tsub_right (mt (Fin.succ_le_succ_iff.mpr h)) _
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [sampleAfter,gaps,prependState,Fin.cons_zero]
    | succ i =>
      simp only [sampleAfter,gaps,prependState,Fin.cons_zero,Fin.cons_succ]
      simp only [ih _ _ mm,add_assoc,add_tsub_cancel_of_le (mt (Fin.zero_le i.succ))]

def unsortStates (e : Equiv.Perm (Fin n)) (z : Fin n → State) : Fin n → State :=
  fun i => z (e.symm i)

theorem measurable_unsort (e : Equiv.Perm (Fin n)) : Measurable (unsortStates e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e.symm i)

def orderedGaps (t : Fin n → ℝ≥0) := gaps n (t ∘ Tuple.sort t)

omit m in
theorem restore_sample (X : Paths.Process Ω) (τ : Ω → ℝ≥0) (t : Fin n → ℝ≥0) :
    unsortStates (Tuple.sort t) ∘ sampleAfter X n (orderedGaps t) τ =
      fun w i => X (τ w + t i) w := by
  funext w i
  simp only [Function.comp_apply,orderedGaps,sample_gaps X τ _ (Tuple.monotone_sort t),
    unsortStates,Equiv.apply_symm_apply]

/-- The order of the coordinates is the caller's order, including ties. -/
def calendarKernel (K : ℝ≥0 → Kernel State State) (t : Fin n → ℝ≥0) :=
  (sampleKernel K n (orderedGaps t)).map (unsortStates (Tuple.sort t))

instance calendar_markov (t : Fin n → ℝ≥0) : IsMarkovKernel (calendarKernel K t) :=
  Kernel.IsMarkovKernel.map _ (measurable_unsort _)

variable {hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}
  {t : Fin n → ℝ≥0}

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.calendar (h : StoppedSample P X K hτ (orderedGaps t))
    (hb : MeasurableSet[hτ.measurableSpace] B) :
    (P.restrict B).map (fun w i => X (τ w + t i) w) =
      calendarKernel K t ∘ₘ (P.restrict B).map (Shift.state τ X) := by
  rw [← restore_sample,← Measure.map_map (measurable_unsort _) h.read,
    h.law B hb,Measure.map_comp _ _ (measurable_unsort _)]
  rfl

omit [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.at_times (h : StoppedSample P X K hτ (orderedGaps t))
    {f : (Fin n → State) → ℝ} (mf : Measurable f)
    (hi : Integrable (fun w => f (fun i => X (τ w + t i) w)) P) :
    (∀ᵐ w ∂P, Integrable f (calendarKernel K t (Shift.state τ X w))) ∧
    P[fun w => f (fun i => X (τ w + t i) w) | hτ.measurableSpace] =ᵐ[P]
      fun w => ∫ z, f z ∂calendarKernel K t (Shift.state τ X w) := by
  have mu := measurable_unsort (Tuple.sort t)
  have eq (w : Ω) : unsortStates (Tuple.sort t) (sampleAfter X n (orderedGaps t) τ w) =
      fun i => X (τ w + t i) w := congrFun (restore_sample X τ t) w
  have b := h.readout (mf.comp mu) (by simpa only [Function.comp_apply,eq] using hi)
  simp only [calendarKernel,Kernel.map_apply _ mu,
    integrable_map_measure mf.aestronglyMeasurable mu.aemeasurable,
    integral_map_of_stronglyMeasurable mu mf.stronglyMeasurable]
  simpa only [Function.comp_apply,eq] using b

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.time_read (h : StoppedSample P X K hτ (orderedGaps t)) :
    Measurable (fun w i => X (τ w + t i) w) := by
  rw [← restore_sample]
  exact (measurable_unsort _).comp h.read

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.time_nonnegative (h : StoppedSample P X K hτ (orderedGaps t))
    (hb : MeasurableSet[hτ.measurableSpace] B)
    {f : (Fin n → State) → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ w in B, f (fun i => X (τ w + t i) w) ∂P) =
      ∫⁻ w in B, ∫⁻ z, f z ∂calendarKernel K t (Shift.state τ X w) ∂P := by
  have ms := h.start.mono hτ.measurableSpace_le le_rfl
  rw [← lintegral_map mf h.time_read,h.calendar hb,
    Measure.lintegral_bind (calendarKernel K t).aemeasurable mf.aemeasurable,
    lintegral_map (mf.lintegral_kernel (κ := calendarKernel K t)) ms]

omit [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.deterministic (s : ℝ≥0)
    (h : StoppedSample P X K (τ:=fun _ => s) (isStoppingTime_const F s) (orderedGaps t))
    {f : (Fin n → State) → ℝ} (mf : Measurable f)
    (hi : Integrable (fun w => f (fun i => X (s + t i) w)) P) :
    P[fun w => f (fun i => X (s + t i) w) | F s] =ᵐ[P]
      fun w => ∫ z, f z ∂calendarKernel K t (X s w) := by
  have he := (h.at_times mf hi).2
  rw [IsStoppingTime.measurableSpace_const] at he
  exact he

end Unified.Theory15
