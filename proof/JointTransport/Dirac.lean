import JointTransport.Copy
import Unified.Local16.StrongWhiteActual

/- Fixed-start conditional path law, on both full normalized arrays.
Only the path is sampled conditionally. The first coordinate keeps the
original driver and filtration. Both copies solve the same equation in
the same usual joint filtration by the joint-law transfer theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.JointTransport
open Couple Stable Local16.Strong Group17.StableArray
open G23.JointLaw (path path_meas path_agrees whiteRecord WhiteData)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance path_ne : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ ξ : ℝ} {a : Index} {μ : FiniteMeasure ℝ} {A : Set ℝ}
    {X : Paths.Process Ω} {v : Paths.Field Ω}

def WhitePathUnique (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {T : Type u} [d : MeasurableSpace T] {R : Measure T} [IsProbabilityMeasure R]
    {H : Filtration ℝ≥0 d} [H.IsComplete R] [H.IsRightContinuous]
    (W : WhiteNoise R H) {X Y : Paths.Process T} {v w : Paths.Field T},
    WhiteWeak W b μ X v → WhiteWeak W b μ Y w → ∀ᵐ z ∂R, ∀ t, X t z = Y t z

def MarkPathUnique (a : Index) (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {T : Type u} [d : MeasurableSpace T] {R : Measure T} [IsProbabilityMeasure R]
    {H : Filtration ℝ≥0 d} [H.IsComplete R] [H.IsRightContinuous]
    (D : MarkedPRM a R H) {X Y : Paths.Process T} {v w : Paths.Field T},
    MarkWeak D b μ X v → MarkWeak D b μ Y w → ∀ᵐ z ∂R, ∀ t, X t z = Y t z

theorem white_record_events (W : WhiteNoise P F) :
    whiteInput W ≤ augment P (MeasurableSpace.comap (whiteRecord W) inferInstance) := by
  obtain ⟨g,hg,he⟩ := Local16.Strong.white_read W
  intro S hS
  obtain ⟨_,⟨B,hB,rfl⟩,he'⟩ := whiteCode_complete W S hS
  refine ⟨whiteRecord W ⁻¹' (g ⁻¹' B),⟨_,hg hB,rfl⟩,he'.trans ?_⟩
  filter_upwards [he] with w hw
  simp only [mem_preimage,hw,Function.comp_apply]

theorem white_record_le (W : WhiteNoise P F) :
    MeasurableSpace.comap (whiteRecord W) inferInstance ≤ whiteInput W := by
  apply measurable_iff_comap_le.mp
  have hv := whiteInput_value W
  let : MeasurableSpace Ω := whiteInput W
  exact measurable_pi_iff.mpr fun i =>
    (hv ((G23.JointLaw.cell i).rectangle (startQ i.val) (stopQ i.val))).const_mul
      (Real.sqrt 2)

theorem mark_record_events (D : MarkedPRM a P F) :
    jumpInput D ≤ augment P (MeasurableSpace.comap (fullArray D .all) inferInstance) := by
  intro S hS
  have h : MeasurableSet[evaluations D .all] S := by
    rw [evaluations_all D]
    exact hS
  obtain ⟨B,hB,he⟩ := (evaluations_set_iff D .all S).mp h
  exact ⟨_,⟨B,hB,rfl⟩,he⟩

theorem mark_record_le (D : MarkedPRM a P F) :
    MeasurableSpace.comap (fullArray D .all) inferInstance ≤ jumpInput D := by
  have h := (fullArray_meas_eval D .all).comap_le
  rw [evaluations_all D] at h
  exact h

theorem white_signal_record (W : WhiteNoise P F) :
    Measurable[augment P (MeasurableSpace.comap (whiteRecord W) inferInstance)]
      (whiteSignal W) := by
  refine Measurable.mono ?_ (white_record_events W) le_rfl
  have hv := whiteInput_value W
  let : MeasurableSpace Ω := whiteInput W
  exact measurable_pi_iff.mpr hv

theorem mark_signal_record (D : MarkedPRM a P F) :
    Measurable[augment P (MeasurableSpace.comap (fullArray D .all) inferInstance)]
      (markSignal D) := by
  have h : Measurable[augment P (JumpBoxes.data D)] (markSignal D) := by
    have heval (A : Set Point) (hA : MeasurableSet A) := JumpBoxes.meas_eval D hA
    have hc := JumpBoxes.meas_count D
    let N := D.N
    let : MeasurableSpace Ω := augment P (JumpBoxes.data D)
    exact (Measure.measurable_of_measurable_coe N heval).prodMk (measurable_pi_iff.mpr hc)
  intro S hS
  obtain ⟨B,hB,he⟩ := h hS
  obtain ⟨C,hC,he'⟩ := mark_record_events D B (jumpCode_le D _ hB)
  exact ⟨C,hC,he.trans he'⟩

theorem causal_white (W : WhiteNoise P F) : Causal P F (whiteRecord W) (whitePast W) := by
  intro t
  refine ⟨(whitePast_le W t).trans inf_le_left,?_⟩
  intro f hf hm
  exact (same_projection (whiteInput_le W) (white_record_le W)
    (white_record_events W) hf).trans (white_causal W t hf hm)

theorem causal_mark (D : MarkedPRM a P F) : Causal P F (fullArray D .all) (jumpPast D) := by
  intro t
  refine ⟨(jumpPast_le D t).trans inf_le_left,?_⟩
  intro f hf hm
  exact (same_projection (jumpInput_le D) (mark_record_le D)
    (mark_record_events D) hf).trans (jump_causal D t hf hm)

theorem Causal.bounded_test {E : Type*} [e : MeasurableSpace E]
    {L : ℝ≥0 → MeasurableSpace Ω} {Z : Ω → E} (h : Causal P F Z L)
    (ha : Adapted F X) (t : ℝ≥0) {f : (Iic t → FiniteMeasure ℝ) → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ q, ‖f q‖ ≤ M) :
    ∃ g : Ω → ℝ, Measurable[L t] g ∧
      P[(fun w => f (fun i : Iic t => X i.val w)) | e.comap Z] =ᵐ[P] g := by
  let k (w : Ω) := f (fun i : Iic t => X i.val w)
  have hm : Measurable[F t] k := by
    let : MeasurableSpace Ω := F t
    exact hf.comp (measurable_pi_iff.mpr fun i => (ha i.val).mono (F.mono i.property) le_rfl)
  have hi : Integrable k P := (integrable_const M).mono'
    (hm.mono (F.le t) le_rfl).aestronglyMeasurable (ae_of_all _ fun w => hb _)
  exact ⟨P[k | L t],stronglyMeasurable_condExp.measurable,(h t).2 k hi hm⟩

set_option maxHeartbeats 1500000 in
theorem conditional_path_dirac_white (W : WhiteNoise P F)
    (_hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) (_hξ : 0 < ξ)
    (h : WhiteWeak W (shifted univ ξ γ) μ X v)
    (hu : WhitePathUnique.{u} (shifted univ ξ γ) μ) :
    (∀ᵐ w ∂P, condDistrib (path μ X) (whiteRecord W) P (whiteRecord W w) =
      Measure.dirac (path μ X w)) ∧ Causal P F (whiteRecord W) (whitePast W) := by
  have hc := causal_white W
  refine ⟨?_,hc⟩
  obtain ⟨T,d,R,hR,hcR,p,y,j⟩ := copy_exists P (G23.JointLaw.white_meas W) (path_meas h.paths)
  let V : WhiteNoise R (j.joint F) :=
    liftWhite W j.left (j.left_past F) (j.indep hc (white_future_le W) W.future)
  have h₁ := h.pull (W:=V) j.left (j.left_past F) (fun _ => .refl _ _)
  have h₂ := transfer_white_weak (V:=V) (y:=y) h (shifted_measurable MeasurableSet.univ ξ γ)
    (j.adapted (path_adapted h.paths)) (j.law (white_meas W) (white_signal_record W))
  apply j.diagonal
  filter_upwards [hu V h₁ h₂,j.left.quasiMeasurePreserving.ae (path_agrees h.paths)]
    with z hz hp
  exact Subtype.ext (funext fun t => (hp t).trans (hz t))

set_option maxHeartbeats 1500000 in
theorem conditional_path_dirac_mark (D : MarkedPRM a P F)
    (_hγ : 1/a.val ≤ γ ∧ γ < 1) (_hξ : 0 < ξ) (hA : MeasurableSet A)
    (_hB : Bornology.IsBounded A) (h : MarkWeak D (shifted A ξ γ) μ X v)
    (hu : MarkPathUnique.{u} a (shifted A ξ γ) μ) :
    (∀ᵐ w ∂P, condDistrib (path μ X) (fullArray D .all) P (fullArray D .all w) =
      Measure.dirac (path μ X w)) ∧ Causal P F (fullArray D .all) (jumpPast D) := by
  have hc := causal_mark D
  refine ⟨?_,hc⟩
  obtain ⟨T,d,R,hR,hcR,p,y,j⟩ := copy_exists P (fullArray_meas_filtered D .all) (path_meas h.paths)
  let J : MarkedPRM a R (j.joint F) :=
    liftPRM D j.left (j.left_past F) (j.indep hc (Shift.futureCounts_le D) D.future)
  have h₁ := h.pull (D:=J) j.left (j.left_past F) (fun _ => .refl _ _)
  have h₂ := transfer_mark_weak (J:=J) (y:=y) h (shifted_measurable hA ξ γ)
    (j.adapted (path_adapted h.paths)) (j.law (mark_meas D) (mark_signal_record D))
  apply j.diagonal
  filter_upwards [hu J h₁ h₂,j.left.quasiMeasurePreserving.ae (path_agrees h.paths)]
    with z hz hp
  exact Subtype.ext (funext fun t => (hp t).trans (hz t))

end Unified.JointTransport

#check @Unified.JointTransport.white_record_events
#print axioms Unified.JointTransport.white_record_events
#check @Unified.JointTransport.white_record_le
#print axioms Unified.JointTransport.white_record_le
#check @Unified.JointTransport.mark_record_events
#print axioms Unified.JointTransport.mark_record_events
#check @Unified.JointTransport.mark_record_le
#print axioms Unified.JointTransport.mark_record_le
#check @Unified.JointTransport.white_signal_record
#print axioms Unified.JointTransport.white_signal_record
#check @Unified.JointTransport.mark_signal_record
#print axioms Unified.JointTransport.mark_signal_record
#check @Unified.JointTransport.causal_white
#print axioms Unified.JointTransport.causal_white
#check @Unified.JointTransport.causal_mark
#print axioms Unified.JointTransport.causal_mark
#check @Unified.JointTransport.Causal.bounded_test
#print axioms Unified.JointTransport.Causal.bounded_test
#check @Unified.JointTransport.conditional_path_dirac_white
#print axioms Unified.JointTransport.conditional_path_dirac_white
#check @Unified.JointTransport.conditional_path_dirac_mark
#print axioms Unified.JointTransport.conditional_path_dirac_mark
