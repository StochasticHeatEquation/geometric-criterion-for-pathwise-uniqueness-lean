import Unified.Theory15.ActualSample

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

def StoppedSample.calendarPast (h : StoppedSample P X K hτ (orderedGaps t)) :
    @Kernel Ω (Fin n → State) hτ.measurableSpace _ :=
  (calendarKernel K t).comap (Shift.state τ X) h.start

instance calendarPast_markov (h : StoppedSample P X K hτ (orderedGaps t)) :
    IsMarkovKernel h.calendarPast := by
  unfold StoppedSample.calendarPast
  infer_instance

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.calendar_restrict (h : StoppedSample P X K hτ (orderedGaps t))
    (hb : MeasurableSet[hτ.measurableSpace] B) :
    (P.restrict B).map (fun w i => X (τ w + t i) w) = (P.restrict B).bind h.calendarPast := by
  have ms := h.start.mono hτ.measurableSpace_le le_rfl
  rw [h.calendar hb,Measure.bind_map ms.aemeasurable (calendarKernel K t).aemeasurable]
  rfl

/-- Retain the original sample point for integration, restricted to the
past sigma algebra on the first coordinate. -/
theorem StoppedSample.past_pair (h : StoppedSample P X K hτ (orderedGaps t))
    (hb : MeasurableSet[hτ.measurableSpace] B) :
    @Measure.map Ω (Ω × (Fin n → State)) m (@MeasurableSpace.prod _ _ hτ.measurableSpace _)
      (fun w => (id w,fun i => X (τ w + t i) w)) (P.restrict B) =
      (@Measure.map Ω Ω m hτ.measurableSpace id (P.restrict B)) ⊗ₘ h.calendarPast := by
  have hx : Measurable[m,hτ.measurableSpace] (id : Ω → Ω) :=
    fun _ hs => hτ.measurableSpace_le _ hs
  have hm := h.calendarPast.measurable.mono hτ.measurableSpace_le le_rfl
  apply Measure.ext_prod
  intro D A hd ha
  have he := congrArg (fun ν : Measure (Fin n → State) => ν A)
    (h.calendar_restrict (hd.inter hb))
  rw [Measure.compProd_apply_prod hd ha,
    @setLIntegral_map Ω Ω m hτ.measurableSpace _ _ _ _ hd
      (h.calendarPast.measurable_coe ha) hx,
    Measure.map_apply (hx.prodMk h.time_read) (hd.prod ha),mk_preimage_prod,
    Measure.restrict_apply ((hx hd).inter (h.time_read ha)),
    Measure.restrict_restrict (hx hd)]
  simp only [Measure.map_apply h.time_read ha,Measure.bind_apply ha hm.aemeasurable,
    Measure.restrict_apply (h.time_read ha)] at he
  rw [inter_right_comm,inter_comm (_ ∩ B)]
  exact he

/-- Conditional law on the original stopped past for any measurable
readout into a standard Borel space, for example a profile or a zoom. -/
theorem StoppedSample.conditional_image (h : StoppedSample P X K hτ (orderedGaps t))
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {f : (Fin n → State) → E} (mf : Measurable f) :
    ∀ᵐ w ∂P, @condDistrib Ω Ω E _ _ _ m hτ.measurableSpace
      (f ∘ fun w i => X (τ w + t i) w) id P _ w =
        (calendarKernel K t (Shift.state τ X w)).map f := by
  let Y := fun w i => X (τ w + t i) w
  have hy : Measurable Y := h.time_read
  let J := h.calendarPast
  have jM : IsMarkovKernel J := calendarPast_markov h
  have hx : Measurable[m,hτ.measurableSpace] (id : Ω → Ω) := fun _ hs => hτ.measurableSpace_le _ hs
  have hu : (@Measure.map Ω Ω m hτ.measurableSpace id P) ⊗ₘ J =
      @Measure.map Ω (Ω × (Fin n → State)) m (@MeasurableSpace.prod _ _ hτ.measurableSpace _)
        (fun w => (id w,Y w)) P := by
    have hpair := h.past_pair (B:=univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hpair
    exact hpair.symm
  have := Kernel.IsMarkovKernel.map J mf
  have he := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ:=P) hx (mf.comp hy)
    (κ:=J.map f) (by
      rw [Measure.compProd_map mf,hu,Measure.map_map
        ((@measurable_id Ω hτ.measurableSpace).prodMap mf) (hx.prodMk hy)]
      rfl)
  have he' := @ae_of_ae_map Ω Ω m hτ.measurableSpace P id (@Measurable.aemeasurable Ω Ω m hτ.measurableSpace id P hx)
    (fun w => @condDistrib Ω Ω E _ _ _ m hτ.measurableSpace (f ∘ Y) id P _ w = (J.map f) w) he
  filter_upwards [he'] with w hw
  exact hw.trans (Kernel.map_apply J mf w)

def toProfiles (z : Fin n → State) := fun i => recoveredProfile (z i)

def fromProfiles (z : Fin n → C(ℝ,ℝ≥0)) := fun i => assemble (z i)

theorem meas_toProfiles : Measurable (@toProfiles n) :=
  Measurable.of_eval fun i => measurable_recover.comp (measurable_pi_apply i)

theorem meas_fromProfiles : Measurable (@fromProfiles n) :=
  Measurable.of_eval fun i => measurable_assemble.comp (measurable_pi_apply i)

def jointDelayLaw (X : Paths.Process Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (t : Fin n → ℝ≥0) :
    @Kernel Ω (Fin n → State) stop.measurableSpace _ :=
  (@condDistrib Ω Ω (Fin n → C(ℝ,ℝ≥0)) _ _ _ m stop.measurableSpace
    (toProfiles ∘ fun w i => X (τ w + t i) w) id P _).map fromProfiles

instance jointDelayLaw_markov : IsMarkovKernel (jointDelayLaw X P hτ t) :=
  Kernel.IsMarkovKernel.map _ meas_fromProfiles

theorem StoppedSample.identify [F.IsComplete P] {α : ℝ} {ξ : Ω → State}
    {u : Paths.Field Ω} (h : StoppedSample P X K hτ (orderedGaps t))
    (hp : RandomPaths P F α ξ X u) (hf : Fixed (path τ X) P) (ht : ∀ i, 0 < t i) :
    ∀ᵐ w ∂P, jointDelayLaw X P hτ t w = calendarKernel K t (Shift.state τ X w) := by
  let Y := fun w i => X (τ w + t i) w
  let R := {z : Fin n → State | ∀ i, z i ∈ regularMeasures}
  have mr : MeasurableSet R := by
    change MeasurableSet {z : Fin n → State | ∀ i, z i ∈ regularMeasures}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurable_pi_apply i measurable_regularMeasures)
  have hr : ∀ᵐ w ∂P, Y w ∈ R := by
    apply ae_all_iff.mpr
    intro i
    exact ((hf.reading (hp.restart hτ).adapted (ht i)).2).mono fun _ he =>
      ⟨recoveredProfile _,(recoveredProfile _).continuous,he⟩
  have hm := h.calendarPast.measurable.mono hτ.measurableSpace_le le_rfl
  have hs : ∀ᵐ w ∂P, ∀ᵐ z ∂h.calendarPast w, z ∈ R := by
    apply Measure.ae_ae_of_ae_bind hm.aemeasurable
    have hu := h.calendar_restrict (B:=univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hu
    rw [← hu]
    exact (ae_map_iff h.time_read.aemeasurable mr).mpr hr
  filter_upwards [h.conditional_image meas_toProfiles,hs] with w hw hz
  rw [jointDelayLaw,Kernel.map_apply _ meas_fromProfiles,hw,
    Measure.map_map meas_fromProfiles meas_toProfiles]
  exact (Measure.map_congr (hz.mono fun _ hr' => funext fun i =>
    assemble_recover (hr' i))).trans Measure.map_id

variable [F.IsComplete P] [F.IsRightContinuous] {u : Paths.Field Ω} {ξ : Ω → State}
  {γ : ℝ} {b : Index} {W : WhiteNoise P F} {N : MarkedPRM b P F}

theorem white_delays (h : WhiteStart W γ ξ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (ht : ∀ i, 0 < t i) :
    ∀ᵐ w ∂P, jointDelayLaw X P stop t w =
      calendarKernel (whiteKernel.{v} h.1.admissible) t (Shift.state τ X w) :=
  (white_sample h stop (orderedGaps t)).identify h.1.paths (h.restart stop).2 ht

theorem jump_delays (h : JumpStart N γ ξ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (ht : ∀ i, 0 < t i) :
    ∀ᵐ w ∂P, jointDelayLaw X P stop t w =
      calendarKernel (jumpKernel.{v} (b:=b) h.1.admissible) t (Shift.state τ X w) :=
  (jump_sample h stop (orderedGaps t)).identify h.1.paths (h.restart stop).2 ht

end Unified.Theory15
