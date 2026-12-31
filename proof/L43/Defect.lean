import L43.Order
import Unified.Theory11.Simple

/-! A predictable field which vanishes in the strip until its first nonzero
sample cannot have such a first sample. A simultaneous batch can therefore
be tested against the strictly earlier history. -/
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

def active (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ) : Set Point :=
  Ioc 0 T ×ˢ U ×ˢ Ioc δ M

def samples (μ : Measure Point) (S : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (Q : ℝ≥0 → ℝ → Prop) : Prop :=
  ∀ p ∈ active S U δ M, μ {p} ≠ 0 → Q p.1 p.2.1

include hu hb in
theorem active_finite (hd : 0 < δ) (M : ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, {p ∈ active T U δ M | D.N ω {p} ≠ 0}.Finite := by
  let W := upperBand a T hu hb hd
  filter_upwards [D.version W,D.all_atoms_ge_one] with ω h hw
  have e : D.N ω (id '' W.carrier) = (D.count W ω : ℝ≥0∞) := by
    rw [image_id]
    exact h
  have hfin := finite_atoms hw (MeasurableEmbedding.id) W.carrier _ e
  exact hfin.subset fun _ hp => ⟨hp.2,hp.1.1,hp.1.2.1,hp.1.2.2.1⟩

omit [IsProbabilityMeasure P] in
theorem energy_zero_of_ae (hf : PredictableField F f) {ω : Ω}
    (h : ∀ᵐ p ∂box S univ, f p.1 ω p.2 = 0) : pathEnergy f S ω = 0 := by
  rw [← power_eq hf, power]
  calc
    _ = ∫⁻ _p, (0 : ℝ≥0∞) ∂box S univ := by
      apply lintegral_congr_ae
      filter_upwards [h] with p hp
      simp [vecTest,hp]
    _ = 0 := by simp

variable [F.IsRightContinuous]

theorem zero_until_energy (hf : PredictableField F f) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
      (p.1 : WithTop ℝ≥0) ≤ energyStop f 0 ω → f p.1 ω p.2.1 = 0 := by
  have hs := hf.isStoppingTime_energyStop 0
  have he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      stopField (energyStop f 0) f p.1 ω p.2 = (0 : ℝ) := by
    filter_upwards with ω
    have h := stopped_power hs hf le_rfl T ω
    exact power_zero (hf.stopField hs) (le_antisymm (by simpa using h) bot_le)
  have hz : PredictableField F (fun _ _ _ => (0 : ℝ)) := measurable_const
  filter_upwards [predictable_equal_at_atoms D (hf.stopField hs) hz he] with ω h p hp ht hu
  have hc : 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ energyStop f 0 ω := ⟨ht.1,hu⟩
  simpa only [stopField,ite_eq_left hc] using h p hp ht

end Unified.Theory11.BandClosure
