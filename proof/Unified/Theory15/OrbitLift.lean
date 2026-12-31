import Unified.Theory15.OrbitProjection
import Unified.CoupleWalsh
import Unified.CouplePRM
import Unified.CoupleJump

/- Transport of the actual solution, with arbitrary source universe.
The filtered-space argument generalizes Theory02.WhiteSpace at 1bdcc597e.
For the driver pullbacks see also Theory02.WhiteLift and Theory01.JumpTerminal.
Here we retain a single map of sample spaces for the entire trajectory. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe u v
variable {Ω : Type u} {Δ : Type v} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {γ : ℝ} {b : Index} {μ : State}
    {X : Paths.Process Ω} {Y : Paths.Process Δ} {z : Paths.Field Ω} {y : Paths.Field Δ}
    {τ : Ω → ℝ≥0} {σ : Δ → ℝ≥0}

/-- Copy a usual filtered space with a prescribed independent future to Type (max u v). -/
theorem lift_future_space {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {J : ℝ≥0 → MeasurableSpace Ω} (h : ∀ s, Indep (F s) (J s) P) :
    ∃ (S : Type (max u v)) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (e : S → Ω), MeasurePreserving e Q P ∧
      (∀ s, @Measurable S Ω (G s) (F s) e) ∧ ∀ s, Indep (G s) ((J s).comap e) Q := by
  let S := ULift.{v} Ω
  let e : S ≃ᵐ Ω := MeasurableEquiv.ulift
  let Q := P.map e.symm
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  let G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S) :=
    { seq := fun s => (F s).map e.symm
      mono' := fun _ _ hs => MeasurableSpace.map_mono (F.mono hs)
      le' := fun s => MeasurableSpace.map_mono (F.le s) }
  have hr : G.IsRightContinuous := by
    constructor
    intro s
    have hs := MeasurableSpace.map_mono (f:=e.symm) (Filtration.IsRightContinuous.RC (𝓕:=F) s)
    rw [Filtration.rightCont_eq] at hs ⊢
    simp only [MeasurableSpace.map_iInf] at hs
    exact hs
  have hc : G.IsComplete Q := by
    constructor
    intro A ha s
    change P.map e.symm A = 0 at ha
    rw [e.symm.map_apply] at ha
    exact Filtration.IsComplete.measurableSet_of_null (𝓕:=F) ha s
  have hp : MeasurePreserving e Q P := by
    refine ⟨e.measurable,?_⟩
    unfold Q
    rw [Measure.map_map e.measurable e.symm.measurable,e.self_comp_symm,Measure.map_id]
  have ha : ∀ s, @Measurable S Ω (G s) (F s) e := fun _ _ hs => hs
  have hi : ∀ s, Indep (G s) (MeasurableSpace.comap e (J s)) Q := by
    intro s
    rw [Indep_iff]
    rintro A _ hA ⟨B,hB,rfl⟩
    unfold Q
    rw [e.symm.map_apply,e.symm.map_apply,e.symm.map_apply]
    exact (Indep_iff _ _ _).mp (h s) (e.symm ⁻¹' A) B hA hB
  exact ⟨S,inferInstance,Q,hQ,G,hr,hc,e,hp,ha,hi⟩


def trajectory (X : Paths.Process Ω) (w : Ω) : Orbit := fun t => X t w

omit [IsProbabilityMeasure P] in
theorem trajectory_meas (ha : Adapted F X) : Measurable (trajectory X) :=
  Measurable.of_eval fun t => (ha t).mono (F.le t) le_rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem trajectory_pull {e : Δ → Ω} (hp : MeasurePreserving e Q P) (ha : Adapted F X) :
    Q.map (trajectory (fun t => X t ∘ e)) = P.map (trajectory X) := by
  change Q.map (trajectory X ∘ e) = _
  rw [← Measure.map_map (trajectory_meas ha) hp.measurable,hp.map_eq]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem white_up {W : WhiteNoise P F} (h : WhiteStart W γ (fun _ => μ) X z) :
    ∃ (S : Type (max u v)) (l : MeasurableSpace S) (R : Measure S) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 l) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (V : WhiteNoise R H) (Z : Paths.Process S) (a : Paths.Field S),
      WhiteStart V γ (fun _ => μ) Z a ∧ R.map (trajectory Z) = P.map (trajectory X) := by
  obtain ⟨S,l,R,p,H,r,c,e,hp,ha,hi⟩ := lift_future_space.{u,v} W.future
  let V := Couple.liftWhite W hp ha hi
  refine ⟨S,l,R,p,H,c,r,V,fun t => X t ∘ e,fun t => z t ∘ e,?_,trajectory_pull hp h.1.paths.adapted⟩
  exact Couple.white_start_lift (V:=V) hp ha (fun _ => .refl _ _) h

theorem jump_up {W : MarkedPRM b P F} (h : JumpStart W γ (fun _ => μ) X z) :
    ∃ (S : Type (max u v)) (l : MeasurableSpace S) (R : Measure S) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 l) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (V : MarkedPRM b R H) (Z : Paths.Process S) (a : Paths.Field S),
      JumpStart V γ (fun _ => μ) Z a ∧ R.map (trajectory Z) = P.map (trajectory X) := by
  obtain ⟨S,l,R,p,H,r,c,e,hp,ha,hi⟩ := lift_future_space.{u,v} W.future
  let V := Couple.liftPRM W hp ha hi
  refine ⟨S,l,R,p,H,c,r,V,fun t => X t ∘ e,fun t => z t ∘ e,?_,trajectory_pull hp h.1.paths.adapted⟩
  refine ⟨⟨h.1.admissible,Couple.paths_lift (f:=e) (X:=X) hp ha h.1.paths,?_⟩,Couple.fixed_lift (f:=e) (X:=X) hp h.2⟩
  intro f hf
  obtain ⟨I,hI,eq⟩ := h.1.equation f hf
  exact ⟨fun t => I t ∘ e,Couple.compensated_lift (f:=e) (E:=V) hp ha (fun _ => .refl _ _) hI,
    hp.quasiMeasurePreserving.ae eq⟩

end Unified.Theory15
