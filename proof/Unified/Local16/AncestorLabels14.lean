import Unified.Local16.StrongSharedKernel
import Unified.Laplace30.PairCost

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
abbrev FM := FiniteMeasure ℝ

/-- Total Borel version of the actual nonnegative ordered increment.
Exceptional unordered inputs are given zero, never used on the actual order event. -/
def rawGap (p : FM × FM) : FM :=
  ⟨p.2.toMeasure-p.1.toMeasure,inferInstance⟩

def gap (p : FM × FM) : FM := by
  classical
  exact if p.1.toMeasure ≤ p.2.toMeasure then rawGap p else 0

theorem gap_raw (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    gap p = rawGap p := by
  classical
  simp only [gap, if_pos ho]

theorem gap_toMeasure (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    (gap p).toMeasure = p.2.toMeasure - p.1.toMeasure := by
  rw [gap_raw p ho]
  rfl

theorem gap_eval (p : FM × FM) {S : Set ℝ} (hS : MeasurableSet S)
    (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    (gap p : Measure ℝ) S = p.2.toMeasure S - p.1.toMeasure S := by
  rw [gap_toMeasure p ho]
  exact Measure.sub_apply hS ho

theorem gap_meas : Measurable gap := by
  classical
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have he : (fun p : FM × FM => (gap p : Measure ℝ) S) =
    fun p => if p.1.toMeasure ≤ p.2.toMeasure then
      p.2.toMeasure S - p.1.toMeasure S else 0 := by
    funext p
    by_cases ho : p.1.toMeasure ≤ p.2.toMeasure
    · rw [gap_eval p hS ho,if_pos ho]
    · simp [gap,ho]
  change Measurable (fun p : FM × FM => (gap p : Measure ℝ) S)
  rw [he]
  exact Measurable.ite SHEClosed.Actual.Tight.Series.measure_order_closed.measurableSet
    (((Measure.measurable_coe hS).comp (measurable_subtypeVal.comp measurable_snd)).sub
      ((Measure.measurable_coe hS).comp (measurable_subtypeVal.comp measurable_fst))) measurable_const

theorem gap_add (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    p.1 + gap p = p.2 := by
  apply Subtype.ext
  change p.1.toMeasure + (gap p).toMeasure = p.2.toMeasure
  rw [gap_toMeasure p ho,add_comm]
  exact Measure.sub_add_cancel_of_le ho

theorem gap_eq_variation (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    gap p = Unified.Local18.Focus.variationState p.2 p.1 := by
  have h := congrArg FiniteMeasure.toMeasure (gap_add p ho)
  rw [FiniteMeasure.toMeasure_add,add_comm] at h
  exact (Unified.Local18.variation_of_sum h.symm).symm

theorem restrict_meas {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun μ : FM => μ.restrict B) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have h : (fun μ : FM => (μ.restrict B : Measure ℝ) S) =
      fun μ : FM => (μ : Measure ℝ) (S ∩ B) := by
    funext μ
    exact Measure.restrict_apply hS
  change Measurable (fun μ : FM => (μ.restrict B : Measure ℝ) S)
  rw [h]
  exact (Measure.measurable_coe (hS.inter hB)).comp measurable_subtypeVal

/-- The paper's actual insertion, lower state plus inside restricted gap. -/
def middle (B : Set ℝ) (p : FM × FM) : FM :=
  p.1 + (gap p).restrict B

theorem middle_meas {B : Set ℝ} (hB : MeasurableSet B) : Measurable (middle B) := by
  unfold middle
  exact measurable_fst.add ((restrict_meas hB).comp gap_meas)

theorem middle_order (B : Set ℝ) (p : FM × FM)
    (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    p.1.toMeasure ≤ (middle B p).toMeasure ∧ (middle B p).toMeasure ≤ p.2.toMeasure := by
  constructor
  · unfold middle
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  · unfold middle
    rw [FiniteMeasure.toMeasure_add,← gap_add p ho,FiniteMeasure.toMeasure_add]
    exact add_le_add_right Measure.restrict_le_self _

theorem gap_middle_inside (B : Set ℝ) (p : FM × FM)
    (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    gap (p.1,middle B p) = (gap p).restrict B := by
  rw [gap_eq_variation _ (middle_order B p ho).1]
  apply Unified.Local18.variation_of_sum
  change (middle B p).toMeasure = ((gap p).restrict B).toMeasure + p.1.toMeasure
  rw [middle,FiniteMeasure.toMeasure_add,add_comm]

theorem middle_complement {B : Set ℝ} (hB : MeasurableSet B)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    gap (middle B p,p.2) = (gap p).restrict Bᶜ := by
  rw [gap_eq_variation _ (middle_order B p ho).2]
  apply Unified.Local18.variation_of_sum
  change p.2.toMeasure = ((gap p).restrict Bᶜ).toMeasure + (middle B p).toMeasure
  rw [middle,FiniteMeasure.toMeasure_add,← add_assoc,
    add_comm ((gap p).restrict Bᶜ).toMeasure p.1.toMeasure,add_assoc,
    add_comm ((gap p).restrict Bᶜ).toMeasure ((gap p).restrict B).toMeasure]
  change _ = p.1.toMeasure + ((gap p).toMeasure.restrict B + (gap p).toMeasure.restrict Bᶜ)
  rw [Measure.restrict_add_restrict_compl hB,← FiniteMeasure.toMeasure_add,gap_add p ho]

def payoff (B : Set ℝ) (ζ : ℝ) (μ : FM) : ℝ :=
  Real.exp (-(μ.toMeasure.real B)/ζ)

theorem payoff_meas {B : Set ℝ} (hB : MeasurableSet B) (ζ : ℝ) :
    Measurable (payoff B ζ) :=
  ((Measure.measurable_coe hB).comp measurable_subtypeVal).ennreal_toReal.neg.div_const ζ |>.exp

theorem payoff_bounds (B : Set ℝ) {ζ : ℝ} (hζ : 0 < ζ) (μ : FM) :
    0 ≤ payoff B ζ μ ∧ payoff B ζ μ ≤ 1 :=
  ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ENNReal.toReal_nonneg) hζ.le)⟩

theorem payoff_anti (B : Set ℝ) {ζ : ℝ} (hζ : 0 < ζ) {μ ν : FM}
    (ho : μ.toMeasure ≤ ν.toMeasure) : payoff B ζ ν ≤ payoff B ζ μ := by
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (ENNReal.toReal_mono (measure_ne_top _ _) (ho B))) hζ.le

def edgeWeight (B : Set ℝ) (ζ m : ℝ) (p : FM × FM) : ℝ :=
  (payoff B ζ p.1 - payoff B ζ p.2)/m

theorem edgeWeight_meas {B : Set ℝ} (hB : MeasurableSet B) (ζ m : ℝ) :
    Measurable (edgeWeight B ζ m) :=
  (((payoff_meas hB ζ).comp measurable_fst).sub ((payoff_meas hB ζ).comp measurable_snd)).div_const m

theorem edgeWeight_nonneg (B : Set ℝ) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    0 ≤ edgeWeight B ζ m p := div_nonneg (sub_nonneg.mpr (payoff_anti B hζ ho)) hm.le

/-- The terminal label is literally the paper weight, not an abstract charge. -/
theorem edgeWeight_exp (B : Set ℝ) {ζ m : ℝ}
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    edgeWeight B ζ m p =
      payoff B ζ p.1 * (1 - Real.exp (-((gap p).toMeasure.real B)/ζ))/m := by
  have he : p.2.toMeasure.real B = p.1.toMeasure.real B + (gap p).toMeasure.real B := by
    rw [← gap_add p ho,FiniteMeasure.toMeasure_add,measureReal_add_apply]
  unfold edgeWeight payoff
  rw [he,show -(p.1.toMeasure.real B + (gap p).toMeasure.real B)/ζ =
    -(p.1.toMeasure.real B)/ζ + (-((gap p).toMeasure.real B)/ζ) by ring,Real.exp_add]
  ring

/-- Original Brownian-label domination before summing any descendants. -/
theorem edgeWeight_le_mass (B : Set ℝ) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    edgeWeight B ζ m p ≤ (gap p).toMeasure.real B / (m*ζ) := by
  rw [edgeWeight_exp B p ho]
  have hz : 0 ≤ (gap p).toMeasure.real B / ζ := div_nonneg ENNReal.toReal_nonneg hζ.le
  have h1 : 1 - Real.exp (-((gap p).toMeasure.real B)/ζ) ≤ (gap p).toMeasure.real B/ζ := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-((gap p).toMeasure.real B/ζ))]
  have h2 : 0 ≤ 1 - Real.exp (-((gap p).toMeasure.real B)/ζ) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr hz))
  apply (div_le_div_of_nonneg_right ((mul_le_of_le_one_left h2 (payoff_bounds B hζ _).2).trans h1) hm.le).trans
  rw [div_div, mul_comm]

/-- Telescoping includes every actual terminal adjacent pair, even when a
gap vanishes identically. -/
theorem adjacent_telescope (B : Set ℝ) (ζ m : ℝ) (u : ℕ → FM) (N : ℕ) :
    ∑ i ∈ Finset.range N, edgeWeight B ζ m (u i,u (i+1)) =
      edgeWeight B ζ m (u 0,u N) := by
  induction N with
  | zero => simp [edgeWeight]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    unfold edgeWeight
    ring

#print axioms gap_meas
#print axioms middle_order
#print axioms gap_middle_inside
#print axioms middle_complement
#print axioms edgeWeight_le_mass
#print axioms adjacent_telescope
end Unified.Local16.Ancestor14
