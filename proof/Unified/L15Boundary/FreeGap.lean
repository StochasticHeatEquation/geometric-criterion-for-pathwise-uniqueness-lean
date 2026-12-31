import Unified.L15Boundary.WhiteSigns
import L43.Genuine17

/-! Insert an existing, unrestricted positive difference in the real
L43 comparison on the original shifted white noise. Only this free
solution, its mass identification and its moment are requested. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
open Unified Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2 Unified.Theory07.Killing Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Conv Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16
open Unified.Theory11.BandClosure Unified.Theory11.White43
open OrderChain OrderChain.StabilityB
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open DS5.RealRows
open scoped Unified.Conv
namespace SHEUnified.PairFive.Separate.Absolute
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 820
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {θ η : Ω → Ω} {D : Set Ω} {q H a K A h k d p₀ : ℝ} {J : ℕ} {L₀ : ℝ≥0}
    {p : Trial P F q H a K A h} {δ ν : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {N : ℝ≥0 → Ω → E} {M : ℝ≥0 → Ω → ℝ}

/-- Interface for the original unconstrained full-line positive gap.
There is no killed process, inverse experiment, calendar, tube,
survival, test pair, stopping identity or covariance estimate here. -/
structure FreeReading (W : WhiteNoise P F) (p : Trial P F q H a K A h)
    (ν : Ω → FiniteMeasure ℝ) (M : ℝ≥0 → Ω → ℝ) where
  c : ℝ≥0 → Ω → ℝ → ℝ
  w : ℝ≥0 → Ω → ℝ → ℝ
  Y : ℝ≥0 → Ω → FiniteMeasure ℝ
  L : ℝ
  pc : PredictableField (laterF F p.t) c
  hL : 0 ≤ L
  bound : ∀ r z y, ‖c r z y‖ ≤ L
  law : states (Shift.white W p.t) (2-p.t) full_line ν (noneInserted (laterF F p.t)) c w Y
  field : actual_prefix (Shift.white W p.t) (2-p.t) (spatialDomain none) (stableHeat none)
    (onD (spatialDomain none) c) w
    (white_start full_line ν (noneInserted (laterF F p.t)))
  root : Root45 P 2 (2-p.t) c w
  mass : ∀ r ≤ 2-p.t, M r =ᵐ[P] RegularizedBounds.mass Y r

theorem initial (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8)
    (known : Measurable[F p.t] ν) (cap : ∀ᵐ z ∂P, total (ν z) ≤ A*h^a) :
    Measurable[laterF F p.t 0] (opening p J ν) ∧
    under P (opening p J ν) ν ∧
    (∀ᵐ z ∂P, ∀ᵐ y ∂(opening p J ν z).toMeasure, ((0:ℝ≥0),y) ∈ graph p.x K q J) ∧
    Integrable (fun z => ((opening p J ν z).mass : ℝ)) P := by
  let B := window p.t p.x K q J p.t
  have hb : MeasurableSet B := by
    obtain ⟨r,_,eq⟩ := (calendar_schedule small p.tx.1 hk p.x q).balls p.t ⟨le_rfl,p.time⟩
    unfold B
    rw [eq]
    exact measurableSet_lt (show Measurable (fun y : ℝ => |y-p.x|) by fun_prop) measurable_const
  have hm : Measurable[F p.t] (opening p J ν) := by
    apply Measurable.subtype_mk (f:=fun z => (opening p J ν z).toMeasure)
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have mν : Measurable[F p.t] (fun z => (ν z).toMeasure) := measurable_subtypeVal.comp known
    simp only [opening,FiniteMeasure.restrict_measure_eq,Measure.restrict_apply hS]
    exact (Measure.measurable_coe (hS.inter hb)).comp mν
  have lower : under P (opening p J ν) ν := by
    refine ae_of_all _ fun z => ?_
    rw [opening,FiniteMeasure.restrict_measure_eq]
    exact Measure.restrict_le_self
  refine ⟨?_,lower,?_,?_⟩
  · unfold laterF
    rwa [Shift.const,add_zero]
  · refine ae_of_all _ fun z => ?_
    rw [opening,FiniteMeasure.restrict_measure_eq]
    filter_upwards [ae_restrict_mem hb] with y hy
    exact at_zero hk hq small p.t hy
  have mm := total_meas.comp (hm.mono (F.le p.t) le_rfl)
  apply (integrable_const (μ:=P) (A*h^a)).mono' mm.aestronglyMeasurable
  filter_upwards [lower,cap] with z le hcap
  change ‖total (opening p J ν z)‖ ≤ A * h ^ a
  rw [Real.norm_of_nonneg (show 0 ≤ total (opening p J ν z) from measureReal_nonneg)]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (le univ)).trans hcap

theorem existing (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8)
    (known : Measurable[F p.t] ν) (cap : ∀ᵐ z ∂P, total (ν z) ≤ A*h^a)
    (a0 : FreeReading W p ν M) : Nonempty (Evolution W p J ν M) := by
  obtain ⟨steps,hplan,width⟩ := actual_plan p.x hk hq small p.tx.1 p.time
  obtain ⟨entry,under0,start,finite⟩ := initial (p:=p) hq hk small known cap
  obtain ⟨b,U,run,sq,read⟩ := Unified.Theory11.Merge43.existing_white hplan width
    entry under0 start a0.pc a0.hL a0.bound a0.law a0.field
  obtain ⟨cal,I,test,dom,_⟩ := read finite a0.root
  exact ⟨⟨steps,cal,a0.c,b,a0.w,U,a0.Y,I,test,dom,a0.mass⟩⟩

/-- The exact local output of R19 Canonical.Post on one label. -/
theorem two_sign (C : ℝ) (hq : 2 < q) (hk : 0 < K) (hh : 0 < h) (hA : 0 < A)
    (small : h ≤ 1/8) (mesh : h = s J)
    (mδ : Measurable[F p.t] δ) (early : Canonical.Early p D X N θ η δ k d p₀ L₀)
    (i : InverseRead W p.t θ η)
    (free : Nonempty (FreeReading W p (D.indicator δ) (gapAt D X p.t θ id))) :
    ∃ r : Bool → Trial P F q H a K A h,
      Canonical.Stopped.{u,0} p D X θ η δ J (r true) (r false) ∧
      ∀ b, FarPair.OnWalsh ((r b).label C hq hk hh (null_test _)) W := by
  obtain ⟨known,cap⟩ := opening_data early mδ hh hA
  have small' : s J ≤ 1/8 := by rwa [← mesh]
  obtain ⟨a0⟩ := free
  obtain ⟨g⟩ := existing (p:=p) hq hk small' known cap a0
  exact both_walsh early i ⟨g,mesh,small',hk,early.swap.forward.cut,known,cap⟩ C hq hh

end SHEUnified.PairFive.Separate.Absolute
