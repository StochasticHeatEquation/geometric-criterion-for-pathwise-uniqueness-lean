import Unified.Theory15.PowerOrbit
import Unified.RenewDensity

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
  {A : Set Ω} {B : Set Δ}

def cadAt (t : ℝ≥0) (p : CadOrbit) : State := p.val t

theorem cadAt_meas (t : ℝ≥0) : Measurable (cadAt t) :=
  (measurable_pi_apply t).comp forgetCad_meas

theorem cadAt_joint : Measurable (Function.uncurry cadAt) :=
  Shift.joint_path (X:=cadAt) cadAt_meas (fun p => p.property)

theorem ScheduleLaw.marginal {μ : State}
    (h : ScheduleLaw P X K (τ:=fun _ => 0) (isStoppingTime_const F 0))
    (hi : ∀ᵐ w ∂P, X 0 w = μ) (L : CadKernel K) (t : ℝ≥0) :
    (L.law μ).map (cadAt t) = P.map (X t) := by
  change (L.law μ).map ((fun p : Orbit => p t) ∘ forgetCad) = _
  rw [← Measure.map_map (measurable_pi_apply t) forgetCad_meas,
    (L.origin μ).unique (h.origin hi),Measure.map_map (measurable_pi_apply t) (h.meas id)]
  have he : (fun p : Orbit => p t) ∘ futureRecord X (fun _ => 0) id = X t := by
    funext w
    change X (0 + t) w = X t w
    rw [zero_add]
  rw [he]

/-- Direct joint measurability by sampling the càdlàg law. The time
parameter varies over the full half-line, including time zero. -/
theorem CadKernel.joint (L : CadKernel K)
    (h : ∀ μ t, (L.law μ).map (cadAt t) = K t μ) :
    Measurable (fun p : ℝ≥0 × State => K p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  let g := fun p : (ℝ≥0 × State) × CadOrbit => cadAt p.1.1 p.2
  have mg : Measurable g := cadAt_joint.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have mf : Measurable ((g ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator (mg hs)
  have hi := mf.lintegral_kernel_prod_right' (κ:=Kernel.prodMkLeft ℝ≥0 L.law)
  convert hi using 1
  funext p
  rw [← h,Measure.map_apply (cadAt_meas _) hs]
  exact (lintegral_indicator_one ((cadAt_meas p.1) hs)).symm

variable {γ : ℝ} {b : Index}

theorem white_projection (hg : 1/2 ≤ γ ∧ γ < 1) (ex : WhiteExists.{v} γ)
    (L : CadKernel (whiteKernel.{v} hg)) (μ : State) (t : ℝ≥0) :
    (L.law μ).map (cadAt t) = whiteKernel.{v} hg t μ := by
  by_cases he : μ = 0
  · subst μ
    obtain ⟨ν,hν⟩ := nonzero_state
    obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex ν hν
    rw [L.zero (white_origin_zero hg ex),Measure.map_dirac' (cadAt_meas t),
      white_kernel_zero W hg]
    rfl
  obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex μ he
  have hs := (white_start_iff.mp h).2
  exact ((white_schedule hs (τ:=fun _ => 0) (isStoppingTime_const F 0)).marginal
    hs.1.paths.initial L t).trans (white_from_state hs t)

theorem white_borel (hg : 1/2 ≤ γ ∧ γ < 1) (ex : WhiteExists.{v} γ) :
    Measurable (fun p : ℝ≥0 × State => whiteKernel.{v} hg p.1 p.2) := by
  obtain ⟨L⟩ := white_cad_kernel hg ex
  exact L.joint (white_projection hg ex L)

theorem jump_projection (hg : 1/b.val ≤ γ ∧ γ < 1) (ex : JumpExists.{v} b γ)
    (L : CadKernel (jumpKernel.{v} (b:=b) hg)) (μ : State) (t : ℝ≥0) :
    (L.law μ).map (cadAt t) = jumpKernel.{v} (b:=b) hg t μ := by
  by_cases he : μ = 0
  · subst μ
    obtain ⟨ν,hν⟩ := nonzero_state
    obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex ν hν
    rw [L.zero (jump_origin_zero hg ex),Measure.map_dirac' (cadAt_meas t),
      jump_kernel_zero W hg]
    rfl
  obtain ⟨Ω,m,P,p,F,c,r,W,X,u,h⟩ := ex μ he
  have hs := (jump_start_iff.mp h).2
  exact ((jump_schedule hs (τ:=fun _ => 0) (isStoppingTime_const F 0)).marginal
    hs.1.paths.initial L t).trans (jump_from_state hs t)

theorem jump_borel (hg : 1/b.val ≤ γ ∧ γ < 1) (ex : JumpExists.{v} b γ) :
    Measurable (fun p : ℝ≥0 × State => jumpKernel.{v} (b:=b) hg p.1 p.2) := by
  obtain ⟨L⟩ := jump_cad_kernel hg ex
  exact L.joint (jump_projection hg ex L)

end Unified.Theory15
