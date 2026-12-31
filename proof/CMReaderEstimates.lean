import CMNormalized
import CMSourceTransfer
import CMMomentJump

/-! Reader-normalized source estimates, with the actual shifted and
rescaled filtration. There is no auxiliary normalized process or a.e.
identification among the hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {ξ γ : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}

open Unified.Local17
open SHEUnified.Group11.Source (Z)

def originalZoom (F : Filtration ℝ≥0 m) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) :=
  Zoom.changed (Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s)) hh

theorem originalZoom_time (F : Filtration ℝ≥0 m) (s : ℝ≥0) {h : ℝ≥0}
    (hh : 0 < h) (v : ℝ≥0) : originalZoom F s hh v = F (s+h*v) :=
  Shift.const F s (h*v)

theorem relative_on_zoom (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (k x : ℝ)
    {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w) :
    Adapted (originalZoom F s hh) (relative W r μ s h k x w) := by
  intro v
  rw [originalZoom_time]
  exact (relative_adapted W hξ hγ hr μ s h k x mw v)

set_option maxHeartbeats 3000000 in
theorem terminal_reader (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (k x C : ℝ)
    {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w)
    {S : Kernel Ω Z} {L D : ℝ≥0∞} {c ε q : ℝ} (hq : 1 ≤ q) (hd : D ≠ ∞)
    (hstat : sourceDiagnostics P (originalZoom F s hh) S (relative W r μ s h k x w) L q)
    (hi : (∫⁻ ω, S ω univ ^ q ∂P) ≠ ∞)
    (ha : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      c ≤ (condLExp (F s) P (fun z => S z univ) ω).toReal ∧
      condLExp (F s) P (fun z => S z univ ^ q) ω ≤ D)
    (hpr : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      P[ticket W (atState r μ (s+h) ⁻¹' profile h x k C)ᶜ | F s] ω ≤ ε) :
    let X := atState r μ (s+h)
    let Δ := delta w X (X ∘ edit (physical s h x))
    terminalEstimates W s w (normMass h (k+1/2) Δ) (normFourth h (k+1/2) x Δ)
      (failed h x k C X Δ) c (outputBound L D) q ε := by
  intro X Δ
  have hG : originalZoom F s hh 0 = F s := by rw [originalZoom_time,mul_zero,add_zero]
  have hx := (relative_adapted W hξ hγ hr μ s h k x mw 1).mono (F.le _) le_rfl
  apply terminal_of_source W hG (show (0:ℝ)< h from hh) (k+1/2) x k C X w Δ hq hd hx hstat
    hi ha _ hpr
  filter_upwards with ω
  simpa only [mul_one] using relative_restore W hh s k x r μ w 1 ω

end DotCM.Mix
#check @DotCM.Mix.originalZoom_time
#print axioms DotCM.Mix.originalZoom_time
#check @DotCM.Mix.relative_on_zoom
#print axioms DotCM.Mix.relative_on_zoom
#check @DotCM.Mix.terminal_reader
#print axioms DotCM.Mix.terminal_reader
