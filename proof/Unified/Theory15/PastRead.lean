import Unified.Theory15.Profiles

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
  {t : Fin n → ℝ≥0}

theorem conditional_pair {Ω : Type*} {g : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hg : g ≤ m)
    {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {Z : Ω → S} {Y : Ω → E} (hz : Measurable[g] Z) (hy : Measurable Y)
    (J : Kernel S E) [IsMarkovKernel J]
    (law : ∀ {A}, MeasurableSet[g] A →
      (P.restrict A).map (fun w => (Z w,Y w)) = (P.restrict A).map Z ⊗ₘ J)
    {f : S × E → ℝ} (mf : Measurable f)
    (hi : Integrable (fun w => f (Z w,Y w)) P) :
    (∀ᵐ w ∂P, Integrable (fun z => f (Z w,z)) (J (Z w))) ∧
    P[fun w => f (Z w,Y w) | g] =ᵐ[P] fun w => ∫ z, f (Z w,z) ∂J (Z w) := by
  have hx := hz.mono hg le_rfl
  let ν := fun A : Set Ω => (P.restrict A).map Z
  have mp := hx.prodMk hy
  have j (A) (ha : MeasurableSet[g] A) :
      Integrable f (ν A ⊗ₘ J) := by
    unfold ν
    rw [← law ha]
    exact (integrable_map_measure mf.aestronglyMeasurable mp.aemeasurable).mpr hi.integrableOn
  have ma := mf.stronglyMeasurable.integral_kernel_prod_right' (κ := J)
  refine ⟨?_,(ae_eq_condExp_of_forall_setIntegral_eq hg hi ?_ ?_
    (ma.comp_measurable hz).aestronglyMeasurable).symm⟩
  · have a := j univ MeasurableSet.univ
    unfold ν at a
    rw [Measure.restrict_univ] at a
    exact ae_of_ae_map hx.aemeasurable
      ((Measure.integrable_compProd_iff a.aestronglyMeasurable).mp a).1
  · intro A ha _
    have ja := j A ha
    have ii := ((Measure.integrable_compProd_iff ja.aestronglyMeasurable).mp ja).2
    have ia := ii.comp_measurable hx
    exact ia.mono' (ma.comp_measurable hx).aestronglyMeasurable
      (ae_of_all _ fun _ => norm_integral_le_integral_norm _)
  · intro A ha _
    have ja := j A ha
    unfold ν at ja
    have eq := Measure.integral_compProd ja
    rw [← law ha,integral_map_of_stronglyMeasurable mp mf.stronglyMeasurable,
      integral_map_of_stronglyMeasurable hx ma] at eq
    exact eq.symm

/-- A past-dependent test includes a zoom with a random center chosen
at the stop. Only integrability under the actual law is required. -/
theorem StoppedSample.past_readout (h : StoppedSample P X K hτ (orderedGaps t))
    {f : Ω × (Fin n → State) → ℝ}
    (mf : Measurable[hτ.measurableSpace.prod inferInstance] f)
    (hi : Integrable (fun w => f (w,fun i => X (τ w + t i) w)) P) :
    (∀ᵐ w ∂P, Integrable (fun z => f (w,z)) (calendarKernel K t (Shift.state τ X w))) ∧
    P[fun w => f (w,fun i => X (τ w + t i) w) | hτ.measurableSpace] =ᵐ[P]
      fun w => ∫ z, f (w,z) ∂calendarKernel K t (Shift.state τ X w) := by
  exact @conditional_pair Ω hτ.measurableSpace m P _ hτ.measurableSpace_le
    Ω _ hτ.measurableSpace _ id _
    (@measurable_id Ω hτ.measurableSpace) h.time_read h.calendarPast (calendarPast_markov h)
    (fun ha => h.past_pair ha) f mf hi

end Unified.Theory15
