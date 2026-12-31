import Unified.DotTakeover.Survival.G19BPower
import Unified.DotTakeover.Survival.G19BMixed
import Unified.DotTakeover.Survival.G19BWhite
import Unified.DotTakeover.Survival.G19BJump

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open Unified.Local18 Unified.Shift Unified.Shift.Endpoint Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup
open scoped NNReal ENNReal Topology BoundedContinuousFunction Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {p : Parameters} {f : Probe} {t r R k l d C : ℝ} {n : ℕ} {J A : Set ℝ}

open Unified.Local17.Physical
variable {i : Option Stable.Index} {γ : ℝ} {ν δ : FM}
    {U Z : Paths.Process Ω} {x z : Paths.Field Ω}

/-- Strict stochastic input. This specifies the original weak integral equation
    with the actual root increment amplitude, before testing against heat flows.
    No tilt, Laplace or backward-test hypothesis occurs. -/
def MixedInput (i : Option Stable.Index) (γ : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
    (δ : FM) (U Z : Paths.Process Ω) : Prop :=
  ∃ u z : Paths.Field Ω, DensityNow P F U u ∧
    RandomPaths P F (orderedAlpha i) (fun _ => δ) Z z ∧
    match i with
    | none =>
      ∃ (W : WhiteNoise P F) (hp : Paths.PredictableField F.predictable (amplitude 2 (2*γ) u z)),
        WhiteEquationAt W δ Z (amplitude 2 (2*γ) u z) hp
    | some a =>
      ∃ D : Stable.MarkedPRM a P F, JumpEquationAt D δ Z (amplitude a.val (a.val*γ) u z)

def CoupledInput (w : OrderedWeakPair.{v} i γ ν δ) : Prop :=
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  MixedInput i γ w.P w.F δ w.U w.Z

section
variable [F.IsComplete P] [F.IsRightContinuous]

set_option maxHeartbeats 1400000 in
theorem mixed_white_data {W W' : WhiteNoise P F}
    (top : Gaussian.WeakSolution W γ μ X x)
    (hu : DensityNow P F U u) (hz : RandomPaths P F 2 (fun _ => δ) Z z)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w)
    {hp : Paths.PredictableField F.predictable (amplitude 2 (2*γ) u z)}
    (eq : WhiteEquationAt W' δ Z (amplitude 2 (2*γ) u z) hp) :
    PhysicalData P F Z (effective (2*γ) u z) (Resolve.white γ top.admissible) := by
  have h := white_evolution (Local17.Zoom.start_of_weak top)
  have hc : ∀ᵐ w ∂P, ∀ T, (∫⁻ q, Clock.power (amplitude 2 (2*γ) u z) 2 w q
      ∂Clock.spaceTime T) < ∞ := mixed_clock (p := Resolve.white γ top.admissible)
        (μ := μ) (z := z) (u := u) h hu (lower_density hz) split
  let w : WhiteInput W' 1 (amplitude 2 (2*γ) u z) :=
    ⟨hp,zero_le_one,fun T => by
      rw [mul_one]
      exact hc.mono fun _ hw => hw T⟩
  exact physical_mixed (p := Resolve.white γ top.admissible) (μ := μ) (δ := δ)
    h hu hz split (linear_white_tilt hz w eq)

set_option maxHeartbeats 1400000 in
theorem mixed_jump_data {a : Stable.Index} {D D' : Stable.MarkedPRM a P F}
    (top : Stable.LocalWeakSolution D γ μ X x)
    (hu : DensityNow P F U u) (hz : RandomPaths P F a.val (fun _ => δ) Z z)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w)
    (eq : JumpEquationAt D' δ Z (amplitude a.val (a.val*γ) u z)) :
    PhysicalData P F Z (effective (a.val*γ) u z) (Resolve.jump a γ top.admissible) := by
  have h := jump_evolution (Local17.Zoom.Jump.start_of_local top)
  have hc := mixed_clock (p := Resolve.jump a γ top.admissible) (μ := μ) (z := z)
    (u := u) h hu (lower_density hz) split
  have term := linear_jump_terminal (a := a) (D := D') (μ := δ)
    (u := amplitude a.val (a.val*γ) u z) hz (amplitude_pred hu.pred hz.predictable a.val (a.val*γ)) hc eq
  exact physical_mixed (p := Resolve.jump a γ top.admissible) (μ := μ) (δ := δ)
    h hu hz split (linear_jump_tilt term)

set_option maxHeartbeats 1400000 in
theorem mixed_laplace (top : orderedWeak i γ P F μ X)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w)
    (input : MixedInput i γ P F δ U Z)
    (hr : 4 ≤ R) (hc : 0 < C) (spec : windowConstants R C (orderedAlpha i) γ) :
    laplaceData P F Z (orderedAlpha i) γ R C := by
  cases i with
  | none =>
    obtain ⟨W,x,hx⟩ := top
    obtain ⟨u,z,hu,hz,W',hp,eq⟩ := input
    exact physical_laplace (p := Resolve.white γ hx.admissible) (γ := γ)
      (u := effective (2*γ) u z) (mixed_white_data hx hu hz split eq)
      rfl hx.admissible.2 hr hc spec
  | some a =>
    obtain ⟨D,x,hx⟩ := top
    obtain ⟨u,z,hu,hz,D',eq⟩ := input
    exact physical_laplace (p := Resolve.jump a γ hx.admissible) (γ := γ)
      (u := effective (a.val*γ) u z) (mixed_jump_data hx hu hz split eq)
      rfl hx.admissible.2 hr hc spec

end

theorem coupled_laplace (w : OrderedWeakPair.{v} i γ ν δ) (input : CoupledInput w)
    (hr : 4 ≤ R) (hc : 0 < C) (spec : windowConstants R C (orderedAlpha i) γ) :
    letI := w.m
    laplaceData w.P w.F w.Z (orderedAlpha i) γ R C := by
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  exact mixed_laplace (δ := δ) w.upper w.split input hr hc spec

/-- The constants are shared by power solutions and the selected mixed increments.
    The latter can start from a zero or a nonzero measure. -/
theorem difference_survival_actual (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ D S : ℝ, 0 < D ∧ 4 ≤ S ∧
    (∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Local17.Physical.Law},
      Theory15.BoundaryPower P F μ X u K (orderedAlpha i) γ →
      shortAndCompact P X μ (powerIndex (orderedAlpha i) γ) D S) ∧
    (∀ {ν δ : FM} (w : OrderedWeakPair.{v} i γ ν δ), CoupledInput w →
      letI := w.m
      shortAndCompact w.P w.Z δ (powerIndex (orderedAlpha i) γ) D S) := by
  obtain ⟨R,C,hr,hc,spec⟩ := choose_constants (orderedAlpha i) γ
  obtain ⟨D,S,hd,hs,one,two⟩ := difference_survival.{v} hg hr hc
  refine ⟨D,S,hd,hs,one,?_⟩
  intro ν δ w input
  letI := w.m
  letI := w.pr
  exact two w (slabs_of_laplace (difference_readings w) hc (coupled_laplace w input hr hc spec))

theorem difference_original_actual (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ)
    (input : ∀ ν δ : FM, ∀ h : δ ≠ 0, CoupledInput (w ν δ h)) :
    originalSurvival w := by
  obtain ⟨D,S,_,_,_,two⟩ := difference_survival_actual.{v} hg
  intro t ht L _
  let C := compactCost (powerIndex (orderedAlpha i) γ) D S t L
  refine ⟨max 0 C,le_max_left ..,?_⟩
  intro ν δ h
  have ans := (two (w ν δ h) (input ν δ h)).2 t ht.1 ht.2 L
  refine ans.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) ?_)
  exact integral_nonneg fun _ => heatKernel_nonneg _ _

end SHEUnified.Group19
end

#check @SHEUnified.Group19.MixedInput
#print axioms SHEUnified.Group19.MixedInput
#check @SHEUnified.Group19.CoupledInput
#print axioms SHEUnified.Group19.CoupledInput
#check @SHEUnified.Group19.mixed_white_data
#print axioms SHEUnified.Group19.mixed_white_data
#check @SHEUnified.Group19.mixed_jump_data
#print axioms SHEUnified.Group19.mixed_jump_data
#check @SHEUnified.Group19.mixed_laplace
#print axioms SHEUnified.Group19.mixed_laplace
#check @SHEUnified.Group19.coupled_laplace
#print axioms SHEUnified.Group19.coupled_laplace
#check @SHEUnified.Group19.difference_survival_actual
#print axioms SHEUnified.Group19.difference_survival_actual
#check @SHEUnified.Group19.difference_original_actual
#print axioms SHEUnified.Group19.difference_original_actual
