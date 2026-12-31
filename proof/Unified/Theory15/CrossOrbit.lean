import Unified.Theory15.OrbitLift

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

omit m in
theorem future_zero (X : Paths.Process Ω) :
    futureRecord X (fun _ => 0) id = trajectory X := by
  funext w t
  change X (0 + t) w = X t w
  rw [zero_add]

theorem ScheduleLaw.trajectory_origin {K : ℝ≥0 → Kernel State State}
    (h : ScheduleLaw P X K (τ:=fun _ => 0) (isStoppingTime_const F 0))
    (hi : ∀ᵐ w ∂P, X 0 w = μ) :
    Origin K μ (P.map (trajectory X)) := by
  rw [← future_zero]
  exact h.origin hi

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem trajectory_eval (ha : Adapted F X) (hb : Adapted G Y)
    (he : P.map (trajectory X) = Q.map (trajectory Y)) (t : ℝ≥0) :
    P.map (X t) = Q.map (Y t) := by
  have eq := congrArg (Measure.map (fun f : Orbit => f t)) he
  rwa [Measure.map_map (measurable_pi_apply t) (trajectory_meas ha),
    Measure.map_map (measurable_pi_apply t) (trajectory_meas hb)] at eq

omit [IsProbabilityMeasure P] in
theorem CadVersion.trajectory (Z : CadVersion P X (fun _ => 0)) :
    (P.map Z.path).map forgetCad = P.map (Theory15.trajectory X) := by
  have he := Z.forget (A:=univ)
  rwa [Measure.restrict_univ,future_zero] at he

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem cad_trajectory_eq (Z : CadVersion P X (fun _ => 0))
    (R : CadVersion Q Y (fun _ => 0))
    (he : P.map (trajectory X) = Q.map (trajectory Y)) :
    P.map Z.path = Q.map R.path :=
  cad_measure_unique (Z.trajectory.trans (he.trans R.trajectory.symm))

variable [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]

theorem white_trajectory {W : WhiteNoise P F} (h : WhiteStart W γ (fun _ => μ) X z) :
    Origin (whiteKernel.{u} h.1.admissible) μ (P.map (trajectory X)) :=
  (white_schedule h (τ:=fun _ => 0) (isStoppingTime_const F 0)).trajectory_origin
    h.1.paths.initial

/-- Lift both actual solutions to the common upper universe. Only there do
we use a single transition family. No equality of kernel choices is assumed. -/
theorem white_across {W : WhiteNoise P F} {V : WhiteNoise Q G}
    (h : WhiteStart W γ (fun _ => μ) X z) (g : WhiteStart V γ (fun _ => μ) Y y) :
    P.map (trajectory X) = Q.map (trajectory Y) := by
  obtain ⟨S,l,R,p,H,c,r,U,Z,a,hs,es⟩ := white_up.{u,v} h
  obtain ⟨S',l',R',p',H',c',r',U',Z',a',hs',es'⟩ := white_up.{v,u} g
  exact es.symm.trans (((white_trajectory hs).unique (white_trajectory hs')).trans es')

theorem white_across_cad {W : WhiteNoise P F} {V : WhiteNoise Q G}
    (h : WhiteStart W γ (fun _ => μ) X z) (g : WhiteStart V γ (fun _ => μ) Y y)
    (U : CadVersion P X (fun _ => 0)) (Z : CadVersion Q Y (fun _ => 0)) :
    P.map U.path = Q.map Z.path :=
  cad_trajectory_eq U Z (white_across h g)

theorem jump_trajectory {W : MarkedPRM b P F} (h : JumpStart W γ (fun _ => μ) X z) :
    Origin (jumpKernel.{u} (b:=b) h.1.admissible) μ (P.map (trajectory X)) :=
  (jump_schedule h (τ:=fun _ => 0) (isStoppingTime_const F 0)).trajectory_origin
    h.1.paths.initial

/-- Lift both actual solutions to the common upper universe. Only there do
we use a single transition family. No equality of kernel choices is assumed. -/
theorem jump_across {W : MarkedPRM b P F} {V : MarkedPRM b Q G}
    (h : JumpStart W γ (fun _ => μ) X z) (g : JumpStart V γ (fun _ => μ) Y y) :
    P.map (trajectory X) = Q.map (trajectory Y) := by
  obtain ⟨S,l,R,p,H,c,r,U,Z,a,hs,es⟩ := jump_up.{u,v} h
  obtain ⟨S',l',R',p',H',c',r',U',Z',a',hs',es'⟩ := jump_up.{v,u} g
  exact es.symm.trans (((jump_trajectory hs).unique (jump_trajectory hs')).trans es')

theorem jump_across_cad {W : MarkedPRM b P F} {V : MarkedPRM b Q G}
    (h : JumpStart W γ (fun _ => μ) X z) (g : JumpStart V γ (fun _ => μ) Y y)
    (U : CadVersion P X (fun _ => 0)) (Z : CadVersion Q Y (fun _ => 0)) :
    P.map U.path = Q.map Z.path :=
  cad_trajectory_eq U Z (jump_across h g)

end Unified.Theory15
