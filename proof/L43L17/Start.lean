import L43L17.Pay
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}


omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem initial_known (hd : Measurable[F p.t] p.δ) :
    Measurable[after F p.t 0] (initial p) := by
  rw [after,Shift.const,add_zero]
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro E hE
  have hD : Measurable[F p.t] (fun z => (p.δ z).toMeasure) := measurable_subtypeVal.comp hd
  have hm := (Measure.measurable_coe (hE.inter (p.borel ⟨le_rfl,p.time⟩))).comp
    hD
  simpa only [initial,FiniteMeasure.restrict_measure_eq,Measure.restrict_apply hE,
    Function.comp_def] using hm

theorem start_under (p : Origin Ω K q j) (P : Measure Ω) : under P (initial p) p.δ := by
  exact ae_of_all _ fun _ => Measure.restrict_le_self

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem start_integrable (hd : Measurable[F p.t] p.δ)
    (hd' : Integrable (fun z => ((p.δ z).mass : ℝ)) P) :
    Integrable (fun z => ((initial p z).mass : ℝ)) P := by
  have hx := (knownMass (initial_known hd)).mono ((after F p.t).le 0) le_rfl
  refine hd'.mono' hx.aestronglyMeasurable ?_
  filter_upwards [start_under p P] with z hz
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hz univ)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem exit_integrable (hd : Measurable[F p.t] p.δ) {C : ℝ}
    (hδ : ∀ᵐ z ∂P, ((p.δ z).mass : ℝ) ≤ C) :
    Integrable (fun z => ((p.δ z).mass : ℝ)) P := by
  refine (integrable_const C).mono' ((knownMass hd).mono (F.le _) le_rfl).aestronglyMeasurable ?_
  filter_upwards [hδ] with z hz
  rwa [Real.norm_of_nonneg (NNReal.coe_nonneg _)]

end DS5.RealRows.Same43
