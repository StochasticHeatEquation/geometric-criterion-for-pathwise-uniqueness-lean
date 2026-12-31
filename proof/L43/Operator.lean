import L43.Potential

/-! The retained region, compensated jump and its predictable correction. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}

variable [F.IsComplete P] [F.IsRightContinuous] {δ : ℝ} (hd : 0 ≤ δ)

def raw (D : MarkedPRM a P F) (hu : MeasurableSet U) (hm : 0 < M)
    (hd : 0 ≤ δ) (T : ℝ≥0) : Integral P F T :=
  MarkScalarActual.integral D
    (show MeasurableSet (bandSet U (Ioc δ M)) from measurable_snd (hu.prod measurableSet_Ioc))
    (show MeasurableSet (Ioc 0 M) from measurableSet_Ioc)
    (second_fin hm a) (fun _ h _ => ⟨hd.trans_lt h.2.1,h.2.2⟩) T

theorem raw_spec (T : ℝ≥0) : MarkScalar (raw D hu hm hd T) D (bandSet U (Ioc δ M)) :=
  MarkScalarActual.spec D _ _ _ _ T

theorem raw_jump (hf : FieldL2 P F T u) (hc : Multiplier F U c L) :
    Jump Conv.basis D (drive A T c u) 0 T (bandSet U (Ioc δ M))
      ((raw D hu hm hd T).vector (drive A T c u)) :=
  MarkScalarActual.vector_spec D
    (show MeasurableSet (bandSet U (Ioc δ M)) from measurable_snd (hu.prod measurableSet_Ioc))
    (show MeasurableSet (Ioc 0 M) from measurableSet_Ioc)
    (second_fin hm a) (fun _ h _ => ⟨hd.trans_lt h.2.1,h.2.2⟩) (hf.drive_input A hc)

def op (D : MarkedPRM a P F) (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hm : 0 < M) (hd : 0 ≤ δ) (T : ℝ≥0) : Integral P F T :=
  corrected a M hu hb (raw D hu hm hd T)

theorem op_adapted (T : ℝ≥0) : ScalarAdapted (op D hu hb hm hd T) :=
  adapted hu hb a M _ (raw_spec D hu hm hd T).adapt

theorem op_rate (T : ℝ≥0) : (op D hu hb hm hd T).a = (capCost a M T U).toNNReal := by
  change (2 * ((second a M).toNNReal : ℝ≥0∞) + 2 * driftFactor a M T U).toNNReal = _
  rw [ENNReal.coe_toNNReal (second_fin hm a)]
  rfl

/-- At one horizon the additive forcing can be arbitrary, including a sum
of strict stopping-time convolutions, and need not itself be in expectation L². -/
def AtTime (B : Integral P F T) (A : Heat) (c u : ScalarField Ω)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
    slice u ω p = G ω p + B.vector (drive A T c u) T ω p

include hc in
theorem at_time (hf : FieldL2 P F T u)
    (h : BandEquation D A T U δ M c u G) : AtTime (op D hu hb hm hd T) A c u G := by
  obtain ⟨X,hx,he⟩ := h T le_rfl
  have e := (raw_spec D hu hm hd T).identify (hf.drive_input A hc) hx
  filter_upwards [e,he] with ω hw hw'
  change ∀ᵐ p ∂Clock.spaceTime T, slice u ω p = G ω p +
    ((raw D hu hm hd T).vector (drive A T c u) T ω -
      vectorDrift a T U M (drive A T c u) ω : Space) p
  rw [hw]
  exact hw'

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.raw_jump
#print axioms Unified.Theory11.BandClosure.at_time
