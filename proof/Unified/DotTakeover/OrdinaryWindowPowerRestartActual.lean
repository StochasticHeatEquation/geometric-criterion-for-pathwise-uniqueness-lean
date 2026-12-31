import Unified.DotTakeover.OrdinaryWindowLawHelpers
import Unified.Local17.KernelProjection
import Unified.Local17.ZoomRead
import Actual.OrderedData
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open OrdinaryWindowPower
open Unified.Local17 (readQ)
open Unified.Local17.Physical (Law focus wide moment focus_meas scaling)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath white_original marked_original)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1200000

theorem wide_measurable : Measurable wide := by
  unfold wide
  exact ((Unified.Local17.Physical.moment_meas (by norm_num : (0:ℝ)<128)).pow_const _).mul
    (((Unified.Local17.Physical.moment_meas (by norm_num : (0:ℝ)<1)).const_add 1).pow_const _)

theorem conditional_zoom_of_transition {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k : ℝ} {L : ClockRoot.Driver P F α} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : SchemePath L .power γ μ X u) {K : Law}
    (tr : ∀ v, Shift.Transition P F X v (K v)) (sc : scaling K k) :
    ConditionalZoomRestart P F X K k := by
  intro H s t x hs hst htH
  have ht : 0<t := hs.trans_le hst
  let r := (H-t).toNNReal
  let d := (t-s).toNNReal
  have htime : r+d=(H-s).toNNReal := by
    dsimp [r,d]
    rw [← Real.toNNReal_add (sub_nonneg.mpr htH) (sub_nonneg.mpr hst)]
    congr 1
    ring
  let f := weight s k x
  have hf : Measurable f := by
    have e : f=wide ∘ focus s k x := funext fun ν => (physical_weight_zoom ν hs k x).symm
    rw [e]
    exact wide_measurable.comp (focus_meas _ _ _)
  have hi : Integrable (fun w => f (X (r+d) w)) P := by
    rw [htime]
    exact weight_integrable sol _ hs k x
  have had := (Strong.path_equation sol).2.1.adapted
  have hk := Unified.Local17.Bands.kernelProjection (s:=r) (t:=d) had (tr d) hf hi
  rw [htime] at hk
  refine hk.trans (Eventually.of_forall fun w => ?_)
  let ν := X r w
  have hq : 0<s/t := div_pos hs ht
  have hcomp (z : FM) : wide (focus (s/t) k 0 (focus t k x z)) = f z := by
    rw [Unified.Local17.Zoom.focus_center hq ht,show t*(s/t)=s by field_simp]
    exact physical_weight_zoom z hs k x
  have hmeas : Measurable (fun z => wide (focus (s/t) k 0 z)) :=
    wide_measurable.comp (focus_meas _ _ _)
  have hscale := sc t (t-s) x ht (sub_nonneg.mpr hst) (by linarith) ν
  have hqEq : (t-s)/t=1-s/t := by field_simp
  change (∫ z, f z ∂K d ν) = readQ K focus k (s/t) wide (focus t k x ν)
  calc
    _ = ∫ z, wide (focus (s/t) k 0 (focus t k x z)) ∂K d ν :=
      integral_congr_ae (Eventually.of_forall fun z => (hcomp z).symm)
    _ = ∫ z, wide (focus (s/t) k 0 z) ∂(K d ν).map (focus t k x) :=
      (integral_map (focus_meas t k x).aemeasurable hmeas.aestronglyMeasurable).symm
    _ = _ := by change _ = _; rw [show d=(t-s).toNNReal from rfl,hscale,hqEq]; rfl

theorem actual_zero_state {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {L : ClockRoot.Driver P F α} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : SchemePath L .power γ μ X u) (hμ : μ=0) (v : ℝ≥0) : ∀ᵐ w ∂P, X v w=0 := by
  have hm := (regularized_bounds sol (B:=μ.mass) le_rfl).1.heat.martingale
  have h0 : RegularizedBounds.mass X 0 =ᵐ[P] 0 := by
    filter_upwards [(Strong.path_equation sol).2.1.initial] with w hw
    simp [RegularizedBounds.mass,hw,hμ]
  have hi := hm.setIntegral_eq (show (0:ℝ≥0)≤v from bot_le) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,integral_congr_ae h0] at hi
  have hi' : (∫ w, RegularizedBounds.mass X v w ∂P)=0 := by simpa using hi.symm
  have he := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w => (X v w).mass.coe_nonneg) (hm.integrable v)).mp hi'
  filter_upwards [he] with w hw
  change ((X v w).mass:ℝ)=0 at hw
  exact (FiniteMeasure.mass_zero_iff _).mp (by exact_mod_cast hw)

theorem zero_zoom_restart {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k : ℝ} {L : ClockRoot.Driver P F α} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : SchemePath L .power γ μ X u) (hμ : μ=0) {K : Law} (hz : ∀ v, K v 0=Measure.dirac 0) :
    ConditionalZoomRestart P F X K k := by
  intro H s t x hs hst htH
  have hwz : ∀ v : ℝ≥0, ∀ᵐ w ∂P, X v w=0 := actual_zero_state sol hμ
  have hwide : wide (0:FM)=0 := by simp [wide,Real.zero_rpow (by norm_num : (1/4:ℝ)≠0)]
  have hweight : weight s k x (0:FM)=0 := by rw [← physical_weight_zoom _ hs,Unified.Local17.Physical.focus_zero,hwide]
  have hza : (fun w => weight s k x (X (H-s).toNNReal w)) =ᵐ[P] 0 := by
    filter_upwards [hwz (H-s).toNNReal] with w hw
    simp [hw,hweight]
  have hexp := condExp_congr_ae (m:=F (H-t).toNNReal) hza
  filter_upwards [hexp,hwz (H-t).toNNReal] with w he hw
  change _ = _
  rw [he,condExp_zero,hw,Unified.Local17.Physical.focus_zero]
  unfold readQ
  rw [hz]
  change (0:ℝ) = ∫ y : FM, wide (focus (s/t) k 0 y) ∂(Measure.dirac (0:FM))
  rw [integral_dirac' (fun y : FM => wide (focus (s/t) k 0 y)) (0:FM)
    (wide_measurable.comp (focus_meas (s/t) k 0)).stronglyMeasurable,
    Unified.Local17.Physical.focus_zero,hwide]

/-- The original canonical power transition kernel, fixed by the driver
exponent before any start or sample grid. -/
def canonicalPowerKernel {α γ : ℝ} (ha : RootAux.Admissible α γ) : Law :=
  if h : α=2 then
    Shift.whiteKernel.{0} (by subst α; exact ⟨ha.power,ha.sub⟩)
  else Shift.jumpKernel.{0} (b:=⟨α,⟨ha.lower,lt_of_le_of_ne ha.upper h⟩⟩) ⟨ha.power,ha.sub⟩

theorem canonical_power_restart {α γ : ℝ} (ha : RootAux.Admissible α γ) :
    PowerRestart α γ (SHEClosed.Joint.scaling α γ) (canonicalPowerKernel ha) := by
  intro Ω m P pp F fc fr dr X u μ sol
  cases dr with
  | white W =>
    have hg : 1/(2:ℝ)≤γ ∧ γ<1 := ⟨ha.power,ha.sub⟩
    have hk : canonicalPowerKernel ha=Shift.whiteKernel.{0} hg := by simp [canonicalPowerKernel]
    rw [hk]
    by_cases hμ : μ=0
    · exact zero_zoom_restart sol hμ (Unified.Local17.Absorb.whiteStateZero W hg)
    · have hsol := white_original sol hμ
      exact conditional_zoom_of_transition sol (fun v => Shift.white_transition hsol v)
        (Unified.Local17.Physical.white_scaling.{0} hg)
  | @marked δ D =>
    have hg : 1/δ.val≤γ ∧ γ<1 := ⟨ha.power,ha.sub⟩
    have hk : canonicalPowerKernel ha=Shift.jumpKernel.{0} (b:=δ) hg := by
      unfold canonicalPowerKernel
      rw [dif_neg δ.property.2.ne]
    rw [hk]
    by_cases hμ : μ=0
    · exact zero_zoom_restart sol hμ (Unified.Local17.Absorb.jumpStateZero D hg)
    · have hsol := marked_original sol hμ
      exact conditional_zoom_of_transition sol (fun v => Shift.jump_transition hsol v)
        (Unified.Local17.Physical.jump_scaling.{0} hg)
end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.conditional_zoom_of_transition
#print axioms Unified.DotTakeover.OrdinaryWindowActual.canonical_power_restart

