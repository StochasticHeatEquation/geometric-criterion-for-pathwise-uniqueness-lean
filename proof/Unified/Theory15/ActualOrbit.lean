import Unified.Theory15.OrbitRead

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
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}
  {later : IsStoppingTime G (fun w => (σ w : WithTop ℝ≥0))}
  {A : Set Ω} {B : Set Δ}

variable {γ : ℝ} {b : Index} {ξ : Ω → State} {η : Δ → State}
  {u : Paths.Field Ω} {z : Paths.Field Δ}

section
variable [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]

theorem white_schedule {W : WhiteNoise P F} (h : WhiteStart W γ ξ X u)
    (st : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    ScheduleLaw P X (whiteKernel.{v} h.1.admissible) st :=
  fun _ d => white_sample h st d

theorem white_common {W : WhiteNoise P F} {D : WhiteNoise Q G}
    (h : WhiteStart W γ ξ X u) (g : WhiteStart D γ η Y z)
    (ha : MeasurableSet[stop.measurableSpace] A) (hb : MeasurableSet[later.measurableSpace] B)
    (hi : (P.restrict A).map (Shift.state τ X) = (Q.restrict B).map (Shift.state σ Y))
    {I : Type*} (r : I → ℝ≥0) :
    (P.restrict A).map (futureRecord X τ r) = (Q.restrict B).map (futureRecord Y σ r) :=
  (white_schedule h stop).common (white_schedule g later) ha hb hi r

theorem jump_schedule {W : MarkedPRM b P F} (h : JumpStart W γ ξ X u)
    (st : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    ScheduleLaw P X (jumpKernel.{v} (b:=b) h.1.admissible) st :=
  fun _ d => jump_sample h st d

theorem jump_common {W : MarkedPRM b P F} {D : MarkedPRM b Q G}
    (h : JumpStart W γ ξ X u) (g : JumpStart D γ η Y z)
    (ha : MeasurableSet[stop.measurableSpace] A) (hb : MeasurableSet[later.measurableSpace] B)
    (hi : (P.restrict A).map (Shift.state τ X) = (Q.restrict B).map (Shift.state σ Y))
    {I : Type*} (r : I → ℝ≥0) :
    (P.restrict A).map (futureRecord X τ r) = (Q.restrict B).map (futureRecord Y σ r) :=
  (jump_schedule h stop).common (jump_schedule g later) ha hb hi r

end

theorem nonzero_state : ∃ ν : State, ν ≠ 0 := by
  let ν : State := ⟨Measure.dirac (0:ℝ),inferInstance⟩
  refine ⟨ν,fun he => ?_⟩
  have h := congrArg (fun M : State => (M : Measure ℝ) univ) he
  change Measure.dirac (0:ℝ) univ = (0 : Measure ℝ) univ at h
  simp at h

def WhiteExists (γ : ℝ) : Prop :=
  ∀ μ : State, μ ≠ 0 →
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (W : WhiteNoise P F) (X : Paths.Process Ω) (u : Paths.Field Ω), Gaussian.Solution W γ μ X u

theorem white_origin_zero (hg : 1/2 ≤ γ ∧ γ < 1) (ex : WhiteExists.{v} γ) :
    Origin (whiteKernel.{v} hg) 0 (Measure.dirac 0) := by
  obtain ⟨ν,hν⟩ := nonzero_state
  obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex ν hν
  have a := white_schedule (null_white W hg) (τ:=fun _ => 0) (isStoppingTime_const F 0)
  have origin := a.origin (μ:=0) (ae_of_all _ fun _ => rfl)
  change Origin _ 0 (P.map (fun _ => (0 : Orbit))) at origin
  simpa using origin

theorem white_orbit (hg : 1/2 ≤ γ ∧ γ < 1) (ex : WhiteExists.{v} γ) :
    Nonempty (OrbitKernel (whiteKernel.{v} hg)) := by
  apply orbit_exists
  intro μ
  by_cases he : μ = 0
  · subst μ
    exact ⟨_,white_origin_zero hg ex⟩
  obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex μ he
  have hs := (white_start_iff.mp h).2
  exact ⟨_,(white_schedule hs (τ:=fun _ => 0)
    (isStoppingTime_const F 0)).origin hs.1.paths.initial⟩

theorem white_orbit_zero (hg : 1/2 ≤ γ ∧ γ < 1) (ex : WhiteExists.{v} γ)
    (L : OrbitKernel (whiteKernel.{v} hg)) : L.law 0 = Measure.dirac 0 :=
  (L.origin 0).unique (white_origin_zero hg ex)

def JumpExists (b : Index) (γ : ℝ) : Prop :=
  ∀ μ : State, μ ≠ 0 →
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (W : MarkedPRM b P F) (X : Paths.Process Ω) (u : Paths.Field Ω), Stable.LocalSolution W γ μ X u

theorem jump_origin_zero (hg : 1/b.val ≤ γ ∧ γ < 1) (ex : JumpExists.{v} b γ) :
    Origin (jumpKernel.{v} (b:=b) hg) 0 (Measure.dirac 0) := by
  obtain ⟨ν,hν⟩ := nonzero_state
  obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex ν hν
  have a := jump_schedule (null_jump W hg) (τ:=fun _ => 0) (isStoppingTime_const F 0)
  have origin := a.origin (μ:=0) (ae_of_all _ fun _ => rfl)
  change Origin _ 0 (P.map (fun _ => (0 : Orbit))) at origin
  simpa using origin

theorem jump_orbit (hg : 1/b.val ≤ γ ∧ γ < 1) (ex : JumpExists.{v} b γ) :
    Nonempty (OrbitKernel (jumpKernel.{v} (b:=b) hg)) := by
  apply orbit_exists
  intro μ
  by_cases he : μ = 0
  · subst μ
    exact ⟨_,jump_origin_zero hg ex⟩
  obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex μ he
  have hs := (jump_start_iff.mp h).2
  exact ⟨_,(jump_schedule hs (τ:=fun _ => 0)
    (isStoppingTime_const F 0)).origin hs.1.paths.initial⟩

theorem jump_orbit_zero (hg : 1/b.val ≤ γ ∧ γ < 1) (ex : JumpExists.{v} b γ)
    (L : OrbitKernel (jumpKernel.{v} (b:=b) hg)) : L.law 0 = Measure.dirac 0 :=
  (L.origin 0).unique (jump_origin_zero hg ex)

end Unified.Theory15
