import L14Term.Order
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Local16
open DotIntegrals.Regularization G23.Fields G23.Coefficient
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal
open Unified.Local17.Physical
namespace SHEUnified.L14Term
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable

open SHEClosed.Actual SHEClosed.Actual.Slice Stable SHEClosed.Actual.Tight
open SHEClosed.Actual.PathSpace SHEClosed.Actual.Driven SHEClosed.Joint
open SHEClosed.Actual.Limit SHEClosed.Conditional
open SHEUnified.Group12.Terminal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P]
    {k : ℕ} {μ ν : FM} {a γ : ℝ} {δ : Stable.Index} {t : ℝ≥0} {b : Scheme a}


def Connects (X U : ProbabilityMeasure FM) (p : Coupling) :=
  p.map Prod.fst = X ∧ p.map Prod.snd = U ∧ ∀ᵐ z ∂p.toMeasure, z ∈ ordered

theorem join (X U : Ω → FM) (mx : Measurable X) (mu : Measurable U)
    (ho : ∀ᵐ ω ∂P, (U ω).toMeasure ≤ (X ω).toMeasure) :
    ∃ p : Coupling, Connects (distribution P X mx) (distribution P U mu) p := by
  let j := fun ω => (X ω,U ω)
  have mj : Measurable j := mx.prodMk mu
  have pr := (Measure.isProbabilityMeasure_map_iff mj.aemeasurable (μ:=P)).mpr inferInstance
  let p : Coupling := ⟨P.map j,pr⟩
  refine ⟨p,?_,?_,?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_fst mj
  · apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_snd mj
  exact (ae_map_iff mj.aemeasurable ordered_closed.measurableSet).mpr ho

def finite (i : Option Stable.Index) (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (μ : FM) (n : ℕ) : ProbabilityMeasure FM :=
  match i with
  | none => gaussianLaw (madeDriver auxiliaryIndex) μ hg.1 hg.2 (t:=1)
      zero_lt_one (k:=n+2) (Nat.succ_pos _)
  | some e => stableLaw (madeDriver e) μ hg.1 hg.2 (t:=1)
      zero_lt_one (k:=n+2) (Nat.succ_pos _)

theorem finite_tendsto {i : Option Stable.Index} (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (μ : FM) : Tendsto (finite i hg μ) atTop (𝓝 (marginal hg μ)) := by
  cases i with
  | none => exact Theory02.WhiteTerminal.finite_limit μ hg zero_lt_one
  | some e => exact Theory01.JumpTerminal.finiteLimit.{0} (δ:=e) μ hg zero_lt_one

theorem finite_ordered {i : Option Stable.Index} (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hm : μ.toMeasure ≤ ν.toMeasure) (n : ℕ) :
    ∃ p : Coupling, Connects (finite i hg ν n) (finite i hg μ n) p := by
  have hk : 0 < n + 2 := Nat.succ_pos _
  cases i with
  | none =>
    let D := madeDriver auxiliaryIndex
    let L := atomic auxiliaryIndex hk
    let g := white_range hg.1 hg.2
    have ha : SHEClosed.Actual.Limit.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
    exact join _ _ (observation_meas D L ν .power hk g ha (t:=1) zero_lt_one)
      (observation_meas D L μ .power hk g ha (t:=1) zero_lt_one)
      (observation_order D L .power hk g hm zero_lt_one)
  | some e =>
    let D := madeDriver e
    let L := truncated e hk
    let g := stable_range e hg.1 hg.2
    have ha : SHEClosed.Actual.Limit.Admissible e.val γ :=
      ⟨e.property.1,e.property.2.le,hg.1,hg.2⟩
    exact join _ _ (observation_meas D L ν .power hk g ha (t:=1) zero_lt_one)
      (observation_meas D L μ .power hk g ha (t:=1) zero_lt_one)
      (observation_order D L .power hk g hm zero_lt_one)

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.finite_tendsto
#print axioms SHEUnified.L14Term.finite_ordered
