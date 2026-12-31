import Unified.Theory15.OrbitKernel
import Unified.Theory15.PastRead

open MeasureTheory ProbabilityTheory Set Filter SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω Δ : Type v} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
  {X : Paths.Process Ω} {Y : Paths.Process Δ} {τ : Ω → ℝ≥0} {σ : Δ → ℝ≥0}
  {K : ℝ≥0 → Kernel State State}
  {stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}
  {later : IsStoppingTime G (fun w => (σ w : WithTop ℝ≥0))}
  {A : Set Ω} {B : Set Ω}

omit [IsProbabilityMeasure P] in
theorem ScheduleLaw.state_meas (h : ScheduleLaw P X K stop) :
    Measurable[stop.measurableSpace] (Shift.state τ X) :=
  (h (fun _ : Fin 0 => 0)).start

def ScheduleLaw.orbitPast (h : ScheduleLaw P X K stop) (L : OrbitKernel K) :
    @Kernel Ω Orbit stop.measurableSpace _ :=
  (L.law).comap (Shift.state τ X) h.state_meas

instance orbitPast_markov (h : ScheduleLaw P X K stop) (L : OrbitKernel K) :
    IsMarkovKernel (h.orbitPast L) := by
  unfold ScheduleLaw.orbitPast
  infer_instance

theorem ScheduleLaw.orbit_restrict (h : ScheduleLaw P X K stop) (L : OrbitKernel K)
    (hb : MeasurableSet[stop.measurableSpace] B) :
    (P.restrict B).map (futureRecord X τ id) = (P.restrict B).bind (h.orbitPast L) := by
  have ms := h.state_meas.mono stop.measurableSpace_le le_rfl
  rw [h.orbit L hb,Measure.bind_map ms.aemeasurable (L.law).aemeasurable]
  rfl

/-- Retain the original sample point for integration, restricted to the
past sigma algebra on the first coordinate. -/
theorem ScheduleLaw.past_pair (h : ScheduleLaw P X K stop) (L : OrbitKernel K)
    (hb : MeasurableSet[stop.measurableSpace] B) :
    @Measure.map Ω (Ω × Orbit) m (@MeasurableSpace.prod _ _ stop.measurableSpace _)
      (fun w => (id w,futureRecord X τ id w)) (P.restrict B) =
      (@Measure.map Ω Ω m stop.measurableSpace id (P.restrict B)) ⊗ₘ (h.orbitPast L) := by
  have hx : Measurable[m,stop.measurableSpace] (id : Ω → Ω) :=
    fun _ hs => stop.measurableSpace_le _ hs
  have hm := (h.orbitPast L).measurable.mono stop.measurableSpace_le le_rfl
  apply Measure.ext_prod
  intro D A hd ha
  have he := congrArg (fun ν : Measure Orbit => ν A)
    (h.orbit_restrict L (hd.inter hb))
  rw [Measure.compProd_apply_prod hd ha,
    @setLIntegral_map Ω Ω m stop.measurableSpace _ _ _ _ hd
      ((h.orbitPast L).measurable_coe ha) hx,
    Measure.map_apply (hx.prodMk (h.meas id)) (hd.prod ha),mk_preimage_prod,
    Measure.restrict_apply ((hx hd).inter ((h.meas id) ha)),
    Measure.restrict_restrict (hx hd)]
  simp only [Measure.map_apply (h.meas id) ha,Measure.bind_apply ha hm.aemeasurable,
    Measure.restrict_apply ((h.meas id) ha)] at he
  rw [inter_right_comm,inter_comm (_ ∩ B)]
  exact he

/-- Conditional law on the original stopped past for any measurable
readout into a standard Borel space, for example a profile or a zoom. -/
theorem ScheduleLaw.conditional_image (h : ScheduleLaw P X K stop) (L : OrbitKernel K)
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {f : Orbit → E} (mf : Measurable f) :
    ∀ᵐ w ∂P, @condDistrib Ω Ω E _ _ _ m stop.measurableSpace
      (f ∘ futureRecord X τ id) id P _ w =
        (L.law (Shift.state τ X w)).map f := by
  let Y := futureRecord X τ id
  have hy : Measurable Y := (h.meas id)
  let J := (h.orbitPast L)
  have jM : IsMarkovKernel J := orbitPast_markov h L
  have hx : Measurable[m,stop.measurableSpace] (id : Ω → Ω) := fun _ hs => stop.measurableSpace_le _ hs
  have hu : (@Measure.map Ω Ω m stop.measurableSpace id P) ⊗ₘ J =
      @Measure.map Ω (Ω × Orbit) m (@MeasurableSpace.prod _ _ stop.measurableSpace _)
        (fun w => (id w,Y w)) P := by
    have hpair := h.past_pair L (B:=univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hpair
    exact hpair.symm
  have := Kernel.IsMarkovKernel.map J mf
  have he := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ:=P) hx (mf.comp hy)
    (κ:=J.map f) (by
      rw [Measure.compProd_map mf,hu,Measure.map_map
        ((@measurable_id Ω stop.measurableSpace).prodMap mf) (hx.prodMk hy)]
      rfl)
  have he' := @ae_of_ae_map Ω Ω m stop.measurableSpace P id (@Measurable.aemeasurable Ω Ω m stop.measurableSpace id P hx)
    (fun w => @condDistrib Ω Ω E _ _ _ m stop.measurableSpace (f ∘ Y) id P _ w = (J.map f) w) he
  filter_upwards [he'] with w hw
  exact hw.trans (Kernel.map_apply J mf w)

/-- A past-dependent test includes a zoom with a random center chosen
at the stop. Only integrability under the actual law is required. -/
theorem ScheduleLaw.past_readout (h : ScheduleLaw P X K stop) (L : OrbitKernel K)
    {f : Ω × Orbit → ℝ}
    (mf : Measurable[stop.measurableSpace.prod inferInstance] f)
    (hi : Integrable (fun w => f (w,futureRecord X τ id w)) P) :
    (∀ᵐ w ∂P, Integrable (fun z => f (w,z)) (L.law (Shift.state τ X w))) ∧
    P[fun w => f (w,futureRecord X τ id w) | stop.measurableSpace] =ᵐ[P]
      fun w => ∫ z, f (w,z) ∂L.law (Shift.state τ X w) := by
  exact @conditional_pair Ω stop.measurableSpace m P _ stop.measurableSpace_le
    Ω _ stop.measurableSpace _ id _
    (@measurable_id Ω stop.measurableSpace) (h.meas id) (h.orbitPast L) (orbitPast_markov h L)
    (fun ha => h.past_pair L ha) f mf hi


theorem ScheduleLaw.nonnegative (h : ScheduleLaw P X K stop) (L : OrbitKernel K)
    (ha : MeasurableSet[stop.measurableSpace] A) {f : Orbit → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ w in A, f (futureRecord X τ id w) ∂P) =
      ∫⁻ w in A, ∫⁻ z, f z ∂L.law (Shift.state τ X w) ∂P := by
  rw [← lintegral_map mf (h.meas id),h.orbit L ha,Measure.lintegral_bind
    L.law.aemeasurable mf.aemeasurable,
    lintegral_map (Measurable.lintegral_kernel mf) (h.state_meas.mono stop.measurableSpace_le le_rfl)]

end Unified.Theory15
