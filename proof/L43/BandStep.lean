import L43.Induction

/-! Two physical fields at the very same PRM. For free positivity use the
diagonal pair. The strip implication is needed only with ordered amplitudes
in the noncompensated input. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

def in_order (u v : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (s : ℝ≥0) (y : ℝ) : Prop :=
  0 ≤ u s ω y ∧ u s ω y ≤ v s ω y

def off_order (u v : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if 0 ≤ u s ω y ∧ u s ω y ≤ v s ω y then (0 : ℝ) else 1

omit m in
theorem off_zero (u v : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    off_order u v s ω y = 0 ↔ in_order u v ω s y := by
  simp [in_order,off_order]

theorem off_pred (h : PredictableField F u) (g : PredictableField F v) :
    PredictableField F (off_order u v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := h
  have hn : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := g
  have he := (measurableSet_le (measurable_const (a := (0 : ℝ))) hm).inter
    (measurableSet_le hm hn)
  exact Measurable.ite he measurable_const measurable_const

variable [F.IsRightContinuous]
include hu hb in
theorem band_induction (hd : 0 < δ) (h : PredictableField F u) (g : PredictableField F v)
    (step : ∀ S ≤ T, ∀ᵐ ω ∂P, samples (D.N ω) S U δ M (in_order u v ω) →
      ∀ᵐ p ∂box S univ, in_order u v ω p.1 p.2) :
    ∀ᵐ ω ∂P, samples (D.N ω) T U δ M (in_order u v ω) ∧
      ∀ᵐ p ∂box T univ, in_order u v ω p.1 p.2 := by
  simp only [samples,← off_zero] at step ⊢
  exact first_defect D hu hb hd (off_pred h g) step

end Unified.Theory11.BandClosure
