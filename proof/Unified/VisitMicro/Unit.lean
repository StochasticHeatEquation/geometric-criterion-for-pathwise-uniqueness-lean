import Unified.VisitMicro.Endpoint
import OB28LocalUnit

/-! L22 GrowthV12. This file only changes the packaging of the start.
No restart, spatial dilation, change of law, or uniformisation occurs here. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
namespace Unified.VisitMicro
open ManyLog Local16 SHEUnified.DC30
universe u
variable {α γ : ℝ}

theorem unit_endpoint : UnitGain.{u} α γ = Endpoint.{u} α γ := rfl

theorem unit_of_log (h : ∀ C G : ℝ, 0 < C → 0 < G → LogGain.{u} α γ C G) :
    UnitGain.{u} α γ := endpoint_of_log h

/-- The reverse implication records the only asymmetry in the signatures.
A radius allowed to be zero can be enlarged without shrinking the conclusion. -/
theorem log_of_unit (h : UnitGain.{u} α γ) (C G : ℝ) (hC : 0 < C) (hG : 0 < G) :
    LogGain.{u} α γ C G := by
  obtain ⟨K,z,hK,hz,hz',run⟩ := h C G hC hG
  refine ⟨K,z,hK,hz,hz',?_⟩
  intro m0 hm0 hz0
  obtain ⟨η,R,hη,_,g⟩ := run m0 hm0 hz0
  refine ⟨η,max 1 R,hη,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro p hw box lo hi
  have pp : IsProbabilityMeasure p.π₀.toMeasure := by
    constructor
    rw [← FiniteMeasure.ennreal_mass,p.π_prob,ENNReal.coe_one]
  have e : (p.base + p.inc).toMeasure =
      p.base.toMeasure + ENNReal.ofReal p.m • p.π₀.toMeasure := by
    rw [FiniteMeasure.toMeasure_add,p.inc_eq,scale_measure]
  have sub : Icc (-R) R ⊆ p.coef.A :=
    (Icc_subset_Icc (neg_le_neg (le_max_right 1 R)) (le_max_right 1 R)).trans hw.2.2
  exact g p.input p.coef _ p.base p.X p.Y p.x p.y p.m p.π₀.toMeasure
    p.upper p.lower p.order e hw.2.1 sub box.2 box.1 lo hi

theorem unit_iff : UnitGain.{u} α γ ↔
    ∀ C G : ℝ, 0 < C → 0 < G → LogGain.{u} α γ C G :=
  ⟨log_of_unit,unit_of_log⟩
end Unified.VisitMicro
