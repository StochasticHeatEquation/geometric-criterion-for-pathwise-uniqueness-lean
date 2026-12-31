import Unified.DotTakeover.GroupSegmentUniform
import Weighted.Scale

/- Recover the literal weighted heat read in the segment units and
   identify the clock on (r,t] under the original mass bias. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

open Unified.Local16 Unified.Couple Unified.Stable
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ d : ℝ} {S : Set ℝ}
    {X : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
    {R : Ω → ℝ≥0 → ℝ → ℝ}


variable {Z : Driver P F a} {r t : ℝ≥0}

omit m in
theorem weighted_start (hs : 0 < s) (k : ℝ) (ν : FM) :
    SHEClosed.Weighted.start ν s k = focus s k 0 ν := by
  apply Subtype.ext
  change (SHEClosed.Weighted.start ν s k : Measure ℝ) =
    ENNReal.ofReal (s^(-k-1/2)) • (ν : Measure ℝ).map (fun z => (z-0)/Real.sqrt s)
  have he : s^(-k-1/2) = (s^k * Real.sqrt s)⁻¹ := by
    rw [Real.rpow_sub hs,Real.rpow_neg hs.le,← Real.sqrt_eq_rpow,div_eq_mul_inv,
      mul_inv_rev,mul_comm]
  rw [SHEClosed.Weighted.start,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_map,he]
  simp only [sub_zero]
  rfl

def weightedRead (Y : Paths.Process Ω) (k : ℝ) (r : ℝ≥0) (s D q : ℝ) (w : Ω) :=
  ∫ z, heatKernel (D-q) z ∂(SHEClosed.Weighted.start (Y (along r s q) w) s k : Measure ℝ)

omit m in
theorem weighted_eq (hs : 0 < s) (Y : Paths.Process Ω) (k : ℝ) (r : ℝ≥0) (D : ℝ) :
    weightedRead Y k r s D = zoomB Y k r s D := by
  funext q w
  rw [weightedRead,weighted_start hs]
  rfl

omit m in
theorem weighted_normalizer (hs : 0 < s) (Y : Paths.Process Ω) (k : ℝ)
    (r : ℝ≥0) {D : ℝ} (hd : 0 < D) (w : Ω) :
    1 + weightedRead Y k r s D 0 w = 1 + s^(-k) * HeatStart.evolve (Y r w) (s*D) 0 := by
  rw [weighted_eq hs,zoomB,sub_zero,along_zero,focus_probe hs hd,centered]

omit m in
theorem weighted_dyadic (hi : i < l) (hj : l ≤ J)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) (frac i l)) (w : Ω) :
    weightedRead Y k (v J l) (scale i) (horizon i l) q w =
      B Y k J i (along (v J l) (scale i) q) w := by
  rw [weighted_eq (scale_pos i),zoomB_eq hi hj hq]

def charge (a : ℝ) (R : Ω → ℝ≥0 → ℝ → ℝ) (r t : ℝ≥0) (w : Ω) :=
  Tail.clock a r t (fun q w z => R w q z) w

omit m in
theorem charge_add (a : ℝ) (R : Ω → ℝ≥0 → ℝ → ℝ) (hrt : r ≤ t) (w : Ω) :
    charge a R 0 t w = charge a R 0 r w + charge a R r t w := by
  have h : Disjoint (Ioc (0:ℝ) r) (Ioc (r:ℝ) t) :=
    disjoint_left.mpr fun _ x y => y.1.not_ge x.2
  unfold charge Tail.clock
  rw [NNReal.coe_zero,← Ioc_union_Ioc_eq_Ioc r.val_nonneg (NNReal.coe_le_coe.mpr hrt)]
  exact lintegral_union measurableSet_Ioc h

theorem accrued_increment (Z : Driver P F a) (hrt : r ≤ t) (ht : t ≤ 2)
    {w : Ω} (hfin : charge a R 0 2 w < ∞) :
    accrued Z R t w - accrued Z R r w = (charge a R r t w).toReal := by
  have h : charge a R 0 t w < ∞ := by
    exact (lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))).trans_lt hfin
  rw [charge_add a R hrt w] at h
  have h₁ := (le_self_add.trans_lt h).ne
  have h₂ := (le_add_self.trans_lt h).ne
  rw [accrued_eq,accrued_eq]
  change (charge a R 0 t w).toReal - (charge a R 0 r w).toReal = _
  rw [charge_add a R hrt w,ENNReal.toReal_add h₁ h₂]
  ring

theorem accrued_interval (Z : Driver P F a) (hs : 0 < s) (hd : 0 < δ) (he : (r:ℝ)+s*δ ≤ 2)
    {w : Ω} (hfin : charge a R 0 2 w < ∞) :
    accrued Z R (along r s δ) w - accrued Z R r w =
      (charge a R r (along r s δ) w).toReal := by
  apply accrued_increment Z _ _ hfin
  · exact NNReal.coe_le_coe.mp (by
      rw [along_coe hs.le hd.le]
      exact le_add_of_nonneg_right (mul_nonneg hs.le hd.le))
  · exact NNReal.coe_le_coe.mp (by rw [along_coe hs.le hd.le]; norm_num; exact he)

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.weighted_start
#print axioms Unified.DotTakeover.Segment.accrued_interval
