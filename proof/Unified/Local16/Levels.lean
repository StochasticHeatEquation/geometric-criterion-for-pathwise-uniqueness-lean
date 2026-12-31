import Unified.Local16.Projection
import Unified.RenewPRMBase

/-! At most countably many deterministic levels of a predictable left
mass can have positive mean count. This avoids a Fubini measurability
assumption on the set of random jump times. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)
  {Z : ℝ≥0 → Ω → ℝ}

theorem avoid_levels (had : Adapted F Z) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hac : Q ≪ P) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ b ∉ S,
      ∀ᵐ ω ∂Q, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 →
        Function.leftLim (fun t => Z t ω) p.1 ≠ exp b := by
  let k := fun z : Ω × Point => log (leftWeight Z z)
  have hk : MarkedPredictable F k := Measurable.log (leftWeight_pred had)
  let S := {b | 0 < (P.prod (intensity a)) {z | k z = b}}
  have hs : S.Countable := Measure.countable_meas_level_set_pos hk.measurable
  refine ⟨S,hs,fun b hb => ?_⟩
  have hp : Shift.predSet F {z | k z = b} := measurableSet_eq_fun hk measurable_const
  have hz : (P.prod (intensity a)) {z | k z = b} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hb)
  filter_upwards [(null_at_atoms D hp.ind hz).filter_mono hac.ae_le,hc.filter_mono hac.ae_le]
    with ω hw h p hn ht he
  apply hw p hn
  change log (leftWeight Z (ω,p)) = b
  rw [leftWeight,upperLeft_eq h ht,he,ENNReal.toReal_ofReal (exp_pos _).le,Real.log_exp]

theorem typical_levels (had : Adapted F Z) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hac : Q ≪ P) :
    ∀ᵐ b : ℝ ∂volume, ∀ᵐ ω ∂Q, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 →
      Function.leftLim (fun t => Z t ω) p.1 ≠ exp b := by
  obtain ⟨S,hS,h⟩ := avoid_levels D had hc hac
  exact (measure_eq_zero_iff_ae_notMem.mp (hS.measure_zero volume)).mono h

end Unified.Local16
