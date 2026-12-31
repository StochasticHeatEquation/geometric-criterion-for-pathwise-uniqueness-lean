import DS5GateMarkedMild09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}
open Unified.Theory15.AfterCut (slab)
open SHEUnified.Group11
open Unified.Theory10 Unified.Couple.Lip
open scoped RealInnerProductSpace
variable {v : Paths.Field Ω} {Y : Paths.Process Ω} {b : ℝ≥0 → Ω → ℝ → ℝ}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

open SHEClosed.Actual (amplitude amplitude_pred)

theorem markGap_eq (reg : Fixed i.val) (hn : 0 ≤ γ) :
    markGap reg.A reg.ξ γ u θ = diff (amplitude reg.scheme γ u)
      (amplitude reg.scheme γ (fun t y => u t (θ y))) := by
  funext t z y
  have h (w : ℝ≥0) : 0 ≤ ((w:ℝ)+reg.ξ)^γ - reg.ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow reg.pos.le (le_add_of_nonneg_left w.coe_nonneg) hn)
  by_cases hy : y ∈ reg.A <;>
    simp [markGap,Edited.coeff,diff,SHEClosed.Actual.amplitude,Fixed.scheme,hy,Real.coe_toNNReal _ (h _)]

theorem markGap_clock (reg : Fixed i.val) (hn : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v)
    (he : ∀ᵐ z ∂P, MemLp (slice (diff u v) z) 2 (Clock.spaceTime 1)) :
    ∀ᵐ z ∂P, Tail.clock i.val 0 1 (diff (amplitude reg.scheme γ u)
      (amplitude reg.scheme γ v)) z ≠ ∞ := by
  let b := diff (amplitude reg.scheme γ u) (amplitude reg.scheme γ v)
  have p : Tail.Pred F b := diff_pred (G:=F) (amplitude_pred reg.scheme γ hu)
    (amplitude_pred reg.scheme γ hv)
  have ha := zero_lt_one.trans i.property.1
  have hn' : ENNReal.ofReal i.val ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  let ν := (Clock.spaceTime 1).restrict (reg.box 1)
  have : IsFiniteMeasure ν := by
    constructor
    rw [show ν univ = Clock.spaceTime 1 (reg.box 1) from Measure.restrict_apply_univ _,
      Conv.spaceTime_eq]
    refine lt_of_le_of_lt (Measure.restrict_le_self _) ?_
    rw [Fixed.box,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (reg.bounded i.property.2).measure_lt_top
  filter_upwards [he] with z hz
  have hm := slice_meas p z
  have hmem : MemLp (slice b z) 2 (Clock.spaceTime 1) := by
    refine hz.of_le_mul (c:=reg.lip γ) hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact amplitude_lip (u:=v) (v:=u) reg hn hl q.1.toNNReal z q.2
  have hpow : MemLp (slice b z) (ENNReal.ofReal i.val) ν :=
    (hmem.mono_measure (show ν ≤ Clock.spaceTime 1 from Measure.restrict_le_self)).mono_exponent
      (by simpa using ENNReal.ofReal_le_ofReal i.property.2.le)
  have fin := (memLp_iff_lintegral_rpow_eNorm_lt_top hn' ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable).mp hpow
  rw [ENNReal.toReal_ofReal ha.le] at fin
  rw [Tail.prod_clock p,NNReal.coe_zero]
  change (∫⁻ q, ‖slice b z q‖ₑ ^ i.val ∂Clock.spaceTime 1) ≠ ∞
  refine ne_top_of_le_ne_top fin.ne ?_
  have hs : MeasurableSet (reg.box 1) := measurableSet_Ioc.prod reg.interval.measurableSet
  unfold ν
  rw [← lintegral_indicator hs]
  apply le_of_eq
  apply lintegral_congr_ae
  rw [Conv.spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with q hq
  by_cases hy : q.2 ∈ reg.A
  · rw [indicator_of_mem (show q ∈ reg.box 1 from ⟨hq,hy⟩)]
  rw [indicator_of_notMem (show q ∉ reg.box 1 from fun e => hy e.2)]
  simp [slice,b,diff,SHEClosed.Actual.amplitude,Fixed.scheme,hy,ha]

#print axioms markGap_eq
#print axioms markGap_clock
end DS5.Gate09
