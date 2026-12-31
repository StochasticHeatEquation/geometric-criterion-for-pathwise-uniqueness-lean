import Unified.Theory15.CadKernel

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

variable {γ : ℝ} {b : Index} {ξ : Ω → State} {u : Paths.Field Ω}

theorem white_cad_kernel (hg : 1/2 ≤ γ ∧ γ < 1) (ex : WhiteExists.{v} γ) :
    Nonempty (CadKernel (whiteKernel.{v} hg)) := by
  apply cad_exists
  intro μ
  by_cases he : μ = 0
  · subst μ
    refine ⟨Measure.dirac zeroCad,?_⟩
    rw [Measure.map_dirac' forgetCad_meas]
    exact white_origin_zero hg ex
  obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex μ he
  have hs := (white_start_iff.mp h).2
  exact (white_schedule hs (τ:=fun _ => 0)
    (isStoppingTime_const F 0)).cad_origin hs.1.paths.initial hs.1.paths.cadlag

theorem white_version [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} (h : WhiteStart W γ ξ X u)
    (st : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) : Nonempty (CadVersion P X τ) :=
  (white_schedule h st).version (h.1.paths.restart st).cadlag

theorem white_future [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} (h : WhiteStart W γ ξ X u) (ex : WhiteExists.{v} γ)
    (st : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    ∃ L : CadKernel (whiteKernel.{v} h.1.admissible), L.law 0 = Measure.dirac zeroCad ∧
      Nonempty (CadVersion P X τ) ∧
      ∀ (Z : CadVersion P X τ) (S : Set Ω), MeasurableSet[st.measurableSpace] S →
        (P.restrict S).map Z.path = L.law ∘ₘ (P.restrict S).map (Shift.state τ X) := by
  obtain ⟨L⟩ := white_cad_kernel h.1.admissible ex
  exact ⟨L,L.zero (white_origin_zero h.1.admissible ex),white_version h st,
    fun Z _ ha => (white_schedule h st).cad_law L Z ha⟩

theorem jump_cad_kernel (hg : 1/b.val ≤ γ ∧ γ < 1) (ex : JumpExists.{v} b γ) :
    Nonempty (CadKernel (jumpKernel.{v} (b:=b) hg)) := by
  apply cad_exists
  intro μ
  by_cases he : μ = 0
  · subst μ
    refine ⟨Measure.dirac zeroCad,?_⟩
    rw [Measure.map_dirac' forgetCad_meas]
    exact jump_origin_zero hg ex
  obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex μ he
  have hs := (jump_start_iff.mp h).2
  exact (jump_schedule hs (τ:=fun _ => 0)
    (isStoppingTime_const F 0)).cad_origin hs.1.paths.initial hs.1.paths.cadlag

theorem jump_version [F.IsComplete P] [F.IsRightContinuous]
    {W : MarkedPRM b P F} (h : JumpStart W γ ξ X u)
    (st : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) : Nonempty (CadVersion P X τ) :=
  (jump_schedule h st).version (h.1.paths.restart st).cadlag

theorem jump_future [F.IsComplete P] [F.IsRightContinuous]
    {W : MarkedPRM b P F} (h : JumpStart W γ ξ X u) (ex : JumpExists.{v} b γ)
    (st : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    ∃ L : CadKernel (jumpKernel.{v} (b:=b) h.1.admissible), L.law 0 = Measure.dirac zeroCad ∧
      Nonempty (CadVersion P X τ) ∧
      ∀ (Z : CadVersion P X τ) (S : Set Ω), MeasurableSet[st.measurableSpace] S →
        (P.restrict S).map Z.path = L.law ∘ₘ (P.restrict S).map (Shift.state τ X) := by
  obtain ⟨L⟩ := jump_cad_kernel h.1.admissible ex
  exact ⟨L,L.zero (jump_origin_zero h.1.admissible ex),jump_version h st,
    fun Z _ ha => (jump_schedule h st).cad_law L Z ha⟩

end Unified.Theory15
