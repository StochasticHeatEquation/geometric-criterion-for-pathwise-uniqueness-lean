import Unified.Local16.BiasPrefixHeatStart
import Unified.Local16.BiasPrefixCombine

open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {Y : Paths.Process Ω} {J : ℕ} {k c K e : ℝ}
    {A : ℝ≥0 → Ω → ℝ}

def clockIncrement (A : ℝ≥0 → Ω → ℝ) (J l : ℕ) (w : Ω) :=
  A (prefixTime J (l-1)) w-A (prefixTime J l) w

def segmentOscillation (Y : Paths.Process Ω) (J : ℕ) (k : ℝ) (i l : ℕ) (w : Ω) : ℝ≥0∞ :=
  ⨆ t : Icc (prefixTime J l) (prefixTime J (l-1)),
    ENNReal.ofReal |biasLowHeight Y J k i t w-biasLowHeight Y J k i (prefixTime J l) w|

def segmentFactor (Y : Paths.Process Ω) (A : ℝ≥0 → Ω → ℝ) (J : ℕ) (k c K : ℝ) (l : ℕ) (w : Ω) : ℝ≥0∞ :=
  max 1 (⨆ i : {i : ℕ // 1 ≤ i ∧ i < l}, segmentOscillation Y J k i l w /
    ENNReal.ofReal ((1+biasLowHeight Y J k i (prefixTime J l) w) *
      (2:ℝ)^(-c*((l:ℝ)-i.val))*(1+clockIncrement A J l w)^K))

theorem biasLowHeight_nonneg (Y : Paths.Process Ω) (J : ℕ) (k : ℝ) (i : ℕ) (v : ℝ≥0) (w : Ω) :
    0 ≤ biasLowHeight Y J k i v w := by unfold biasLowHeight; positivity

theorem segment_step {i l : ℕ} (hi : 1 ≤ i) (hil : i < l) {w : Ω}
    (hA : 0 ≤ clockIncrement A J l w) (hfin : segmentFactor Y A J k c K l w ≠ ∞) :
    biasLowHeight Y J k i (prefixTime J (l-1)) w-biasLowHeight Y J k i (prefixTime J l) w ≤
      (1+biasLowHeight Y J k i (prefixTime J l) w)*(2:ℝ)^(-c*((l:ℝ)-i))*
        (segmentFactor Y A J k c K l w).toReal*(1+clockIncrement A J l w)^K := by
  let b := (1+biasLowHeight Y J k i (prefixTime J l) w)*(2:ℝ)^(-c*((l:ℝ)-i))*(1+clockIncrement A J l w)^K
  have pb : 0 < b := by
    unfold b
    exact mul_pos (mul_pos (by linarith [biasLowHeight_nonneg Y J k i (prefixTime J l) w]) (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos (by linarith) _)
  have subt : prefixTime J (l-1) ∈ Icc (prefixTime J l) (prefixTime J (l-1)) :=
    ⟨prefixTime_antitone J (Nat.sub_le l 1),le_rfl⟩
  have hsup : ENNReal.ofReal |biasLowHeight Y J k i (prefixTime J (l-1)) w-biasLowHeight Y J k i (prefixTime J l) w| ≤
      segmentOscillation Y J k i l w := le_iSup_of_le ⟨_,subt⟩ le_rfl
  have hseg : segmentOscillation Y J k i l w / ENNReal.ofReal b ≤ segmentFactor Y A J k c K l w := by
    apply le_trans (le_iSup (fun i : {i : ℕ // 1 ≤ i ∧ i < l} =>
      segmentOscillation Y J k i l w / ENNReal.ofReal ((1+biasLowHeight Y J k i (prefixTime J l) w)*(2:ℝ)^(-c*((l:ℝ)-i.val))*(1+clockIncrement A J l w)^K)) ⟨i,hi,hil⟩)
    exact le_max_right .. 
  have h' := (ENNReal.div_le_iff ((ENNReal.ofReal_pos.mpr pb).ne') ENNReal.ofReal_ne_top).mp hseg
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) (hsup.trans h')
  rw [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal pb.le] at hreal
  exact (le_abs_self _).trans (hreal.trans_eq (by unfold b; ring))

def SegmentFourthInput (Q : Measure Ω) (F : Filtration ℝ≥0 m)
    (Y : Paths.Process Ω) (A : ℝ≥0 → Ω → ℝ) (J : ℕ) (k c K e : ℝ) (D : ℝ≥0∞) : Prop :=
  (∀ l, 1 ≤ l → l ≤ J → Measurable[F (prefixTime J (l-1))] (segmentFactor Y A J k c K l)) ∧
  (∀ l, 1 ≤ l → l ≤ J → ∀ G : Set Ω, MeasurableSet[F (prefixTime J l)] G →
    ∫⁻ w in G, (segmentFactor Y A J k c K l w)^(4*e) ∂Q ≤ D*Q G)

end Unified.Local16
#print axioms Unified.Local16.segment_step
