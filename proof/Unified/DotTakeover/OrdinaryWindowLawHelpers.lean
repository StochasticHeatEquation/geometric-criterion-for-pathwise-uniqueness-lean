import Unified.DotTakeover.OrdinaryWindowRestart
import Unified.DotTakeover.OrdinaryWindowTruncatedPower
import Unified.DotTakeover.OrdinaryWindowRate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open TruncatedSpectral OrdinaryWindowPower OrdinaryWindowLR
open ClosedWindow (chance terminal chance_physical WhitePowerTerminal MarkedPowerTerminal)
open Strong (Fixed)
abbrev FM := FiniteMeasure ℝ
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc

def UniformBridge (a γ k D d : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 inferInstance} [F.IsComplete P] [F.IsRightContinuous]
    {dr : ClockRoot.Driver P F a} {b : SHEClosed.Conditional.Scheme a}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM},
    SchemePath dr b γ μ X u → HalfDrop P X μ k γ D d

def PowerRestart (a γ k : ℝ) (K : Unified.Local17.Physical.Law) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 inferInstance} [F.IsComplete P] [F.IsRightContinuous]
    {dr : ClockRoot.Driver P F a} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM},
    SchemePath dr .power γ μ X u → ConditionalZoomRestart P F X K k

def SpectralBound (K : Unified.Local17.Physical.Law) (k ρ A : ℝ) : Prop :=
  ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM, Unified.Local17.readQ K Unified.Local17.Physical.focus k q
    Unified.Local17.Physical.wide ν ≤ A*q^ρ*Unified.Local17.Physical.wide ν

theorem chance_le_one (s k x : ℝ) (J : Set ℝ) (Q : ProbabilityMeasure FM) :
    chance s k x J Q ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ

theorem chance_finite (s k x : ℝ) (J : Set ℝ) (Q : ProbabilityMeasure FM) : chance s k x J Q ≠ ⊤ :=
  ((chance_le_one s k x J Q).trans_lt ENNReal.one_lt_top).ne

theorem normalized_high {H b k x : ℝ} (hH : 0 < H) (μ : FM)
    (h : H^k/b < HeatStart.evolve μ H x) :
    1/b ≤ heatRead H k H x μ := by
  have h' := mul_le_mul_of_nonneg_left h.le (Real.rpow_nonneg hH.le (-k))
  rw [show H^(-k)*(H^k/b) = 1/b by rw [← mul_div_assoc,← Real.rpow_add hH,neg_add_cancel,Real.rpow_zero]] at h'
  exact h'

theorem relative_support {H R L : ℝ} (m : ℝ≥0) {p : ℝ × FM}
    (hp : p ∈ relativeFamily (cutRadius H R L) m) :
    ∀ᵐ y ∂p.2.toMeasure, y ∈ Icc (p.1-(L*R)*Real.sqrt H) (p.1+(L*R)*Real.sqrt H) := by
  have h := (FiniteMeasure.null_iff_toMeasure_null _ _).mp hp.2.2
  exact ae_iff.mpr h

/-- Actual common-driver comparison and Gaussian tail estimate, with no
conditional law assumption. The lower cutoff is halved. -/
theorem white_order_cut (b0 : Fixed 2) {γ : ℝ} (ha : RootAux.Admissible 2 γ)
    {Q : FM → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} b0.regular γ μ R → R = Q μ)
    (μ : FM) (v : ℝ≥0) {s c C k R : ℝ} (hs : 0 < s) (hc : 0 < c) (hR : 1 ≤ R) (x : ℝ) :
    let H := (v:ℝ)+s
    let b := s/H
    let B := H^k/b
    let L := cutoffLog k b
    HeatStart.evolve μ H (x-nearShift H R) ≤ 2*B →
    HeatStart.evolve μ H (x+nearShift H R) ≤ 2*B →
    chance s k x (Icc c C) (terminal v (Q μ)) ≤
      chance s k x (Icc (c/2) C) (terminal v (Q (cut μ H R L x)))+
        ENNReal.ofReal (((8/c)*Real.exp (1/2))*b^2) := by
  intro H b B L hl hr
  have hH : 0 < H := by dsimp [H]; positivity
  let p := chance s k x (Icc c C) (terminal v (Q μ))
  let q := chance s k x (Icc (c/2) C) (terminal v (Q (cut μ H R L x)))
  have h := OrdinaryWindow.white_ordered_window b0 ha huQ (cut μ H R L x) μ (cut_le μ H R L x) v hs hc k x (C:=C)
  change p.toReal ≤ q.toReal+(2/c)*s^(-k)*(HeatStart.evolve μ H x-HeatStart.evolve (cut μ H R L x) H x) at h
  have he := mul_le_mul_of_nonneg_left (discarded_heat μ (L:=L) hH hR hl hr) (show 0 ≤ (2/c)*s^(-k) by positivity)
  have h' := h.trans (add_le_add le_rfl he)
  rw [tail_price hs hH hc] at h'
  have h'' := ENNReal.ofReal_le_ofReal h'
  have hp : p ≠ ⊤ := chance_finite _ _ _ _ _
  have hq : q ≠ ⊤ := chance_finite _ _ _ _ _
  rw [ENNReal.ofReal_toReal hp,ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hq] at h''
  exact h''

theorem marked_order_cut (δ : Stable.Index) (b0 : Fixed δ.val) {γ : ℝ} (ha : RootAux.Admissible δ.val γ)
    {Q : FM → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) b0.regular γ μ R → R = Q μ)
    (μ : FM) (v : ℝ≥0) {s c C k R : ℝ} (hs : 0 < s) (hc : 0 < c) (hR : 1 ≤ R) (x : ℝ) :
    let H := (v:ℝ)+s
    let b := s/H
    let B := H^k/b
    let L := cutoffLog k b
    HeatStart.evolve μ H (x-nearShift H R) ≤ 2*B →
    HeatStart.evolve μ H (x+nearShift H R) ≤ 2*B →
    chance s k x (Icc c C) (terminal v (Q μ)) ≤
      chance s k x (Icc (c/2) C) (terminal v (Q (cut μ H R L x)))+
        ENNReal.ofReal (((8/c)*Real.exp (1/2))*b^2) := by
  intro H b B L hl hr
  have hH : 0 < H := by dsimp [H]; positivity
  let p := chance s k x (Icc c C) (terminal v (Q μ))
  let q := chance s k x (Icc (c/2) C) (terminal v (Q (cut μ H R L x)))
  have h := OrdinaryWindow.marked_ordered_window δ b0 ha huQ (cut μ H R L x) μ (cut_le μ H R L x) v hs hc k x (C:=C)
  change p.toReal ≤ q.toReal+(2/c)*s^(-k)*(HeatStart.evolve μ H x-HeatStart.evolve (cut μ H R L x) H x) at h
  have he := mul_le_mul_of_nonneg_left (discarded_heat μ (L:=L) hH hR hl hr) (show 0 ≤ (2/c)*s^(-k) by positivity)
  have h' := h.trans (add_le_add le_rfl he)
  rw [tail_price hs hH hc] at h'
  have h'' := ENNReal.ofReal_le_ofReal h'
  rw [ENNReal.ofReal_toReal (chance_finite _ _ _ _ _),ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal (chance_finite _ _ _ _ _)] at h''
  exact h''

end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.white_order_cut
#print axioms Unified.DotTakeover.OrdinaryWindowActual.marked_order_cut
#print axioms Unified.DotTakeover.OrdinaryWindowActual.normalized_high
#print axioms Unified.DotTakeover.OrdinaryWindowActual.relative_support
