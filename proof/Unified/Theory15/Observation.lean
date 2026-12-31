import Unified.Theory15.Stopped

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

variable {hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}
  {d : Fin n → ℝ≥0}

/-- Full conditional distribution expressed by all past restrictions.
The kernel is defined on the original stopped sigma algebra. -/
def StoppedSample.kernel (h : StoppedSample P X K hτ d) :
    @Kernel Ω (Fin n → State) hτ.measurableSpace _ :=
  (sampleKernel K n d).comap (Shift.state τ X) h.start

instance stopped_markov (h : StoppedSample P X K hτ d) : IsMarkovKernel h.kernel := by
  unfold StoppedSample.kernel
  infer_instance

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.restrict (h : StoppedSample P X K hτ d)
    (hb : MeasurableSet[hτ.measurableSpace] B) :
    (P.restrict B).map (sampleAfter X n d τ) = (P.restrict B).bind h.kernel := by
  have ms := h.start.mono hτ.measurableSpace_le le_rfl
  rw [h.law B hb,Measure.bind_map ms.aemeasurable (sampleKernel K n d).aemeasurable]
  rfl

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.nonnegative (h : StoppedSample P X K hτ d)
    (hb : MeasurableSet[hτ.measurableSpace] B)
    {f : (Fin n → State) → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ w in B, f (sampleAfter X n d τ w) ∂P) =
      ∫⁻ w in B, ∫⁻ z, f z ∂sampleKernel K n d (Shift.state τ X w) ∂P := by
  rw [← lintegral_map mf h.read,h.restrict hb,
    Measure.lintegral_bind (h.kernel.measurable.mono hτ.measurableSpace_le le_rfl).aemeasurable
      mf.aemeasurable]
  rfl

omit [∀ t, IsMarkovKernel (K t)] in
/-- A real observation need only be integrable along the actual sample.
Sectionwise integrability follows almost surely for the visited starts. -/
theorem StoppedSample.readout (h : StoppedSample P X K hτ d)
    {f : (Fin n → State) → ℝ} (mf : Measurable f)
    (i : Integrable (fun w => f (sampleAfter X n d τ w)) P) :
    (∀ᵐ w ∂P, Integrable f (sampleKernel K n d (Shift.state τ X w))) ∧
    P[fun w => f (sampleAfter X n d τ w) | hτ.measurableSpace] =ᵐ[P]
      fun w => ∫ z, f z ∂sampleKernel K n d (Shift.state τ X w) := by
  let J := sampleKernel K n d
  have ms := h.start.mono hτ.measurableSpace_le le_rfl
  let L := J.comap (Shift.state τ X) ms
  have eq (A) (ha : MeasurableSet[hτ.measurableSpace] A) :
      (P.restrict A).map (sampleAfter X n d τ) = L ∘ₘ P.restrict A := h.restrict ha
  have j (A) (ha : MeasurableSet[hτ.measurableSpace] A) :
      Integrable f (L ∘ₘ P.restrict A) := by
    rw [← eq A ha]
    exact (integrable_map_measure mf.aestronglyMeasurable h.read.aemeasurable).mpr i.integrableOn
  have a := j univ MeasurableSet.univ
  rw [Measure.restrict_univ] at a
  have ma : StronglyMeasurable[hτ.measurableSpace] (fun w =>
      ∫ z, f z ∂J (Shift.state τ X w)) :=
    (mf.stronglyMeasurable.integral_kernel (κ := J)).comp_measurable h.start
  refine ⟨Measure.ae_integrable_of_integrable_comp a,
    (ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le i ?_ ?_
      ma.aestronglyMeasurable).symm⟩
  · intro A ha _
    have ja := j A ha
    rw [Measure.comp_eq_comp_const_apply] at ja
    exact ja.integral_comp
  · intro A ha _
    have ja := j A ha
    rw [Measure.comp_eq_comp_const_apply] at ja
    rw [← integral_map_of_stronglyMeasurable h.read mf.stronglyMeasurable,eq A ha,
      Measure.comp_eq_comp_const_apply,Kernel.integral_comp ja]
    rfl

omit [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.bounded (h : StoppedSample P X K hτ d)
    {f : (Fin n → State) → ℝ} (mf : Measurable f)
    {C : ℝ} (bc : ∀ z, ‖f z‖ ≤ C) :
    P[fun w => f (sampleAfter X n d τ w) | hτ.measurableSpace] =ᵐ[P]
      fun w => ∫ z, f z ∂sampleKernel K n d (Shift.state τ X w) :=
  (h.readout mf ((integrable_const C).mono' (mf.comp h.read).aestronglyMeasurable
    (ae_of_all _ fun _ => bc _))).2

omit [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.event (h : StoppedSample P X K hτ d)
    {A : Set (Fin n → State)} (ha : MeasurableSet A) :
    P[fun w => A.indicator (fun _ => (1 : ℝ)) (sampleAfter X n d τ w) | hτ.measurableSpace] =ᵐ[P]
      fun w => (sampleKernel K n d (Shift.state τ X w)).real A := by
  have he := h.bounded ((measurable_const (a := (1 : ℝ))).indicator ha)
    (C := 1) (by intro z; by_cases hz : z ∈ A <;> simp [hz])
  exact he.trans (ae_of_all _ fun _ => integral_indicator_one ha)

end Unified.Theory15
