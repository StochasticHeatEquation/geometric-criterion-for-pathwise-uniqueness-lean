import JointTransport.RigidBox
import Unified.AbsorbedSpectral.Original

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law}

open Unified.AbsorbedSpectral
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic

/-- The forgetful map retains both fields, both paths, the filtration
and one actual driver for both weak solutions. Its observations on
the original sample space have the identical joint distribution. -/
theorem records_weak_pair (p : Pair.{v} i γ L) (Q : ProbabilityMeasure Slice) :
    records k s p Q ↔ GlobalRecords k s (RawPair.ofPair p) Q := Iff.rfl

theorem localSup_weak_pair (p : Pair.{v} i γ L) (c : ℝ) :
    localSup Φ k s t c p = errorSup Φ k s t c (RawPair.ofPair p) := rfl

/-- Reindex the whole absorbed identity at the two physical real
times used in the original pair argument. The interval of the
supremum and the prescribed limiting law are unchanged. -/
theorem absorbed_original_times (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (a : chartData Φ) (hm : Measurable Φ)
    (hw : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) t)
    {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : Tendsto b atTop (𝓝 c))
    (p : ℕ → RawPair.{v} i γ) (Q : ℕ → ProbabilityMeasure Slice)
    (R : ProbabilityMeasure Slice)
    (obs : ∀ n, GlobalRecords (powerIndex (orderedAlpha i) γ) s (p n) (Q n))
    (lim : Tendsto Q atTop (𝓝 R))
    (err : Tendsto (fun n => errorSup Φ (powerIndex (orderedAlpha i) γ)
      s t (b n) (p n)) atTop (𝓝 0)) :
    (∀ᵐ z ∂(R : Measure Slice), atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2) ∧
    ∀ f : ℝ → ℝ, control f → ∀ᵐ z ∂(R : Measure Slice),
      identityAt (chartValue a) γ c f (read z.1.1) (read z.1.2) := by
  have es : (s.toNNReal:ℝ) = s := Real.coe_toNNReal _ hs.1.le
  have et : (t.toNNReal:ℝ) = t := Real.coe_toNNReal _ ht.1.le
  have lt : s.toNNReal < t.toNNReal := by
    apply NNReal.coe_lt_coe.mp
    rw [es,et]
    exact hs.2
  have top : t.toNNReal < 1 := by
    apply NNReal.coe_lt_coe.mp
    rw [et,NNReal.coe_one]
    exact ht.2
  have inner : s.toNNReal ∈ Ioo (0:ℝ≥0) 1 :=
    ⟨Real.toNNReal_pos.mpr hs.1,lt.trans top⟩
  exact Unified.AbsorbedSpectral.absorbed_spectral_identity a hm hw hg inner lt top hc hb
    p Q R (by rw [es]; exact obs) lim (by rw [es,et]; exact err)

/-- This specializes the complete L05 conclusion to the original
sequence of pairs. The control is fixed before taking the full set. -/
theorem absorbed_fixed_actual (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (a : chartData Φ) (hm : Measurable Φ)
    (hw : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ) (ht : t ∈ Ioo (0:ℝ) 1) :
    fixedControlOnLevels.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ (chartValue a) := by
  intro s hs p Q R b c recQ hc hb err lim f hf m
  have obs : ∀ n, GlobalRecords (powerIndex (orderedAlpha i) γ) s
      (RawPair.ofPair (p n)) (Q n) :=
    fun n => (records_weak_pair (p n) (Q n)).mp (recQ n)
  have hit := absorbed_original_times hg a hm hw ht hs hc hb
    (fun n => RawPair.ofPair (p n)) Q R obs lim err
  filter_upwards [hit.2 f hf] with z hz
  intro _ _
  exact hz

theorem absorbed_input_actual (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral K k ρ Φ) (a : chartData Φ) (ht : t ∈ Ioo (0:ℝ) 1) :
    absorbedInput.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ (chartValue a) :=
  (absorbed_fixed_actual (L := L) hg a e.meas e.weight ht).to_absorbed

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.records_weak_pair
#print axioms Unified.JointTransport.Rigidity.records_weak_pair
#check @Unified.JointTransport.Rigidity.localSup_weak_pair
#print axioms Unified.JointTransport.Rigidity.localSup_weak_pair
#check @Unified.JointTransport.Rigidity.absorbed_original_times
#print axioms Unified.JointTransport.Rigidity.absorbed_original_times
#check @Unified.JointTransport.Rigidity.absorbed_fixed_actual
#print axioms Unified.JointTransport.Rigidity.absorbed_fixed_actual
#check @Unified.JointTransport.Rigidity.absorbed_input_actual
#print axioms Unified.JointTransport.Rigidity.absorbed_input_actual
