import STV8DriverRead

/-! The selected full and restricted starts, calendar and integrability
needed for the stable L43 comparison already follow from R25. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}
open DS5.Config (Sample probLaw driver)
open DS5.Push (upper lower image cell times spaces bandAt)
open Group17.StableArray (futureArray)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Gate09 (selected)
variable {j : Stable.Index} {γ C p₀ : ℝ} {he : 0 < ε}
    {p : Origin (Sample j) K q J}
    {W : Sample j → ℝ} {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {μ : State}

variable {reg : Fixed j.val}


open DS5.Gate09 (Ticket seed)
open DS5.Grid DS5.Detection
open SHEUnified.PairFive (labels)
open RectangleScreen (Label)
variable {hq : 2 < q} {hk : 0 < K} {small : s J ≤ 1/8}
    {base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J)}
    {δ : Sample j → State} {S : Set (Sample j)} {B : ℝ}
    {tail : ℝ≥0 → Sample j → State}

open Unified.Local16
variable {β L d ξ radius : ℝ} {N : ℕ} {hA : 0 ≤ A}
    {weight : Label (s J) → Sample j → ℝ}

set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 900

open Unified.Theory10 Unified.Theory10.Window Unified.DotTakeover.L44
open SHEUnified.PairFive.Separate.Absolute (graph at_zero actual_plan)
open DS5.RealRows.Sign.Elapsed (atCut future)
open SHEUnified.R2
open Unified.Stable (MarkedPRM)
namespace Gate
variable (g : Gate base he X δ S k b 0 p₀)


include g in
theorem prepare (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8)
    (hA : 0 ≤ A) (md : Measurable[DS5.Config.F j base.t] δ) :
    let ν := S.indicator δ
    let ξ := initial base ν
    let G := graph base.x K q J
    let F' := atCut (DS5.Config.F j) base.t
    Measurable[F' 0] ν ∧ Measurable[F' 0] ξ ∧ under (probLaw j) ξ ν ∧
    (∀ᵐ z ∂probLaw j, ∀ᵐ y ∂(ξ z).toMeasure, ((0:ℝ≥0),y) ∈ G) ∧
    Integrable (fun z => ((ξ z).mass:ℝ)) (probLaw j) ∧
      ∃ steps, Plan G steps (2-base.t) ∧ ∀ z ∈ steps, z.domain.1 < z.domain.2 := by
  intro ν ξ G F'
  have hb : MeasurableSet (window base.t base.x K q J base.t) := by
    obtain ⟨r,_,eq⟩ := (calendar_schedule small base.tx.1 hk base.x q).balls
      base.t ⟨le_rfl,base.time⟩
    rw [eq]
    exact measurableSet_lt (show Measurable (fun y : ℝ => |y-base.x|) by fun_prop) measurable_const
  have n : Measurable[DS5.Config.F j base.t] ν := md.indicator g.mc
  have m : Measurable[DS5.Config.F j base.t] ξ := by
    apply Measurable.subtype_mk (f:=fun z => (ξ z).toMeasure)
    apply Measure.measurable_of_measurable_coe
    intro R mr
    have mν : Measurable[DS5.Config.F j base.t] (fun z => (ν z).toMeasure) :=
      measurable_subtypeVal.comp n
    simp only [ξ,initial,FiniteMeasure.restrict_measure_eq,Measure.restrict_apply mr]
    exact (Measure.measurable_coe (mr.inter hb)).comp mν
  have lower : under (probLaw j) ξ ν := by
    refine ae_of_all _ fun z => ?_
    rw [show ξ = initial base ν from rfl,initial,FiniteMeasure.restrict_measure_eq]
    exact Measure.restrict_le_self
  refine ⟨?_,?_,lower,?_,?_,actual_plan base.x hk hq small base.tx.1 base.time⟩
  · rwa [show F' 0 = DS5.Config.F j base.t by unfold F' atCut; rw [Shift.const,add_zero]]
  · rwa [show F' 0 = DS5.Config.F j base.t by unfold F' atCut; rw [Shift.const,add_zero]]
  · refine ae_of_all _ fun z => ?_
    rw [show ξ = initial base ν from rfl,initial,FiniteMeasure.restrict_measure_eq]
    filter_upwards [ae_restrict_mem hb] with y hy
    exact at_zero hk hq small base.t hy
  have mm := total_meas.comp (m.mono ((DS5.Config.F j).le base.t) le_rfl)
  apply (integrable_const (μ:=probLaw j) (A*(s J)^a)).mono' mm.aestronglyMeasurable
  filter_upwards [lower,g.sel] with z le selected
  change ‖total (ξ z)‖ ≤ A*(s J)^a
  rw [Real.norm_of_nonneg (show 0 ≤ total (ξ z) from measureReal_nonneg)]
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (le univ)).trans
  change total (S.indicator δ z) ≤ _
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    exact (selected hz).1.2.2.2.1
  · rw [indicator_of_notMem hz]
    simpa [total] using mul_nonneg hA (Real.rpow_nonneg (s_pos J).le a)

end Gate
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Gate.prepare
