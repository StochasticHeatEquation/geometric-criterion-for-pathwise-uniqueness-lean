import Unified.DotTakeover.GroupSegmentBare
import Unified.BiasedShift.Probability

/- Exact event comparison using the public L05 Probability module.
   The upper/lower order in L05 is opposite to the process letters here.
   r is the physical start, b the time scale, h the segment duration in
   its dimensionless coordinates. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
open Unified.Local17.Physical (FM)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ d C D x : ℝ} {S : Set ℝ}
    {X Y : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
    {R : Ω → ℝ≥0 → ℝ → ℝ} {r b h : ℝ≥0}

omit m in
theorem along_time (r b q : ℝ≥0) :
    along r b q = Window05.time r b q := by
  have e : (r:ℝ)+(b:ℝ)*(q:ℝ) = (Window05.time r b q:ℝ) := by
    simp only [Window05.time,NNReal.coe_add,NNReal.coe_mul]
  rw [along,e]
  simp

theorem window_read (hb : 0 < b) {q : ℝ≥0} (hq : (q:ℝ) < D) (w : Ω) :
    weightedRead Y (scaling a γ) r b D q w = Window05.B Y r b a γ D q w := by
  have hp : 0 < (b:ℝ) := hb
  rw [weighted_eq hp,zoom_physical hp hq (right_mem_Icc.mpr q.val_nonneg),
    along_time,Window05.B_eq Y r a γ hb hq]
  rfl

omit m in
theorem weighted_bdd (hb : 0 < b) (hD : (h:ℝ) < D)
    {w : Ω} (hc : IsCadlag (fun t => Y t w)) :
    BddAbove ((fun q => |weightedRead Y (scaling a γ) r b D q w -
      weightedRead Y (scaling a γ) r b D 0 w|) '' Icc (0:ℝ) h) := by
  have hp : 0 < (b:ℝ) := hb
  have ht := Window05.time_lt_pole r hb hD
  have hu := read_bdd (k:=scaling a γ) hp hc ht r
  apply hu.mono
  rintro _ ⟨q,hq,rfl⟩
  have hm : along r b q ∈ Icc r (Window05.time r b h) := by
    constructor
    · apply NNReal.coe_le_coe.mp
      rw [along_coe hp.le hq.1]
      exact le_add_of_nonneg_right (mul_nonneg hp.le hq.1)
    · apply NNReal.coe_le_coe.mp
      rw [along_coe hp.le hq.1]
      simp only [Window05.time,NNReal.coe_add,NNReal.coe_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hq.2 hp.le) _
  refine ⟨_,hm,?_⟩
  dsimp only
  rw [weighted_eq hp,zoom_physical hp hD hq,zoom_physical hp hD (left_mem_Icc.mpr h.val_nonneg),
    along_zero]
  rfl

theorem normalized_read (hb : 0 < b) {q : ℝ≥0} (hq : (q:ℝ) < D) (w : Ω) :
    |BiasedShift.normalizedInc Y r b a γ D q w| =
      |weightedRead Y (scaling a γ) r b D q w - weightedRead Y (scaling a γ) r b D 0 w| /
        Window05.initial Y r b a γ D w := by
  have hD : ((0:ℝ≥0):ℝ) < D := by simpa using q.val_nonneg.trans_lt hq
  have h0 := window_read (Y:=Y) (r:=r) (a:=a) (γ:=γ) hb hD w
  rw [NNReal.coe_zero] at h0
  rw [BiasedShift.normalizedInc,abs_div,abs_of_nonneg (zero_le_one.trans
    (Window05.initial_ge Y r b a γ D w)),window_read hb hq,h0]

theorem normalized_swing (hb : 0 < b) (hD : (h:ℝ) < D)
    {w : Ω} (hc : IsCadlag (fun t => Y t w)) (L : ℝ) :
    L < swing (fun q => weightedRead Y (scaling a γ) r b D q w) 0 h /
      (1 + weightedRead Y (scaling a γ) r b D 0 w) ↔
      ∃ q ≤ h, L < |BiasedShift.normalizedInc Y r b a γ D q w| := by
  have h0 : 1+weightedRead Y (scaling a γ) r b D 0 w = Window05.initial Y r b a γ D w := by
    have ht : ((0:ℝ≥0):ℝ) < D := by simpa using h.val_nonneg.trans_lt hD
    simpa only [NNReal.coe_zero,Window05.initial] using
      congrArg (fun z : ℝ => 1+z) (window_read (Y:=Y) (r:=r) (a:=a) (γ:=γ) hb ht w)
  have hm := zero_lt_one.trans_le (Window05.initial_ge Y r b a γ D w)
  rw [h0,lt_div_iff₀ hm,swing,lt_csSup_iff (weighted_bdd hb hD hc)
    (Set.Nonempty.image _ ⟨0,left_mem_Icc.mpr h.val_nonneg⟩)]
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,hq'⟩
    refine ⟨q.toNNReal,Real.toNNReal_le_iff_le_coe.mpr hq.2,?_⟩
    have ht : (q.toNNReal:ℝ) < D := by rw [Real.coe_toNNReal _ hq.1]; exact hq.2.trans_lt hD
    rw [normalized_read hb ht,Real.coe_toNNReal _ hq.1,lt_div_iff₀ hm]
    exact hq'
  rintro ⟨q,hq,hq'⟩
  have he := NNReal.coe_le_coe.mpr hq
  rw [normalized_read hb (he.trans_lt hD),lt_div_iff₀ hm] at hq'
  exact ⟨_,⟨(q:ℝ),⟨q.val_nonneg,he⟩,rfl⟩,hq'⟩

theorem weighted_failure (hb : 0 < b) (hD : (h:ℝ) < D)
    {w : Ω} (hc : IsCadlag (fun t => Y t w)) :
    w ∈ weightedEvent Y R a (scaling a γ) (BiasedShift.c a γ) (BiasedShift.K a γ) r b h D x ↔
      w ∈ BiasedShift.failure Y r b h a γ D x (fun t w z => R w t z) := by
  rw [weightedEvent,mem_ofPred_eq,along_time,normalized_swing hb hD hc]
  rfl

theorem relative_scheme (h : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (X Y : Paths.Process Ω) (u y : Paths.Field Ω) :
    (fun t w z => relative S ξ γ X Y u y w t z) =
      BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y := by
  funext t w z
  rw [relative,regularGap,shifted_read hξ hS hb hf (BiasedShift.g_pos h).le,
    shifted_read hξ hS hb hf (BiasedShift.g_pos h).le]
  rfl

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.weighted_failure
#print axioms Unified.DotTakeover.Segment.relative_scheme
