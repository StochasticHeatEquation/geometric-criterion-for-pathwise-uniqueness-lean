import Unified.DotTakeover.GroupSegmentHeatTwo
import Unified.Local16.BiasPrefixPhysicalActual

/- Transport only observations made by time two. No claim of a stochastic
   equation for the time-capped paths is needed for the prefix argument. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local17.Physical (FM)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment

variable {Ω : Type*} {X Y : Paths.Process Ω}
    {J i l : ℕ} {k a δ C K c : ℝ} {A : ℝ≥0 → Ω → ℝ}

theorem mesh_time_le_two (J i : ℕ) : prefixTime J i ≤ 2 :=
  (prefixTime_le_one J i).trans (by norm_num)

theorem observed_mass {t : ℝ≥0} (ht : t ≤ 2) (w : Ω) :
    massDifference (observedToTwo X) (observedToTwo Y) w t = massDifference X Y w t := by
  simp only [massDifference,observed_at ht]

theorem observed_height {t : ℝ≥0} (ht : t ≤ 2) (w : Ω) :
    biasLowHeight (observedToTwo Y) J k i t w = biasLowHeight Y J k i t w := by
  simp only [biasLowHeight,observed_at ht]

theorem observed_oscillation (w : Ω) :
    segmentOscillation (observedToTwo Y) J k i l w = segmentOscillation Y J k i l w := by
  unfold segmentOscillation
  apply iSup_congr
  intro t
  have ht : (t:ℝ≥0) ≤ 2 := t.property.2.trans (mesh_time_le_two J (l-1))
  rw [observed_height ht,observed_height (mesh_time_le_two J l)]

theorem observed_factor :
    segmentFactor (observedToTwo Y) A J k c K l = segmentFactor Y A J k c K l := by
  funext w
  simp only [segmentFactor,observed_oscillation,observed_height (mesh_time_le_two J l)]

theorem observed_penalty (w : Ω) :
    prefixPenalty (fun t w => massDifference (observedToTwo X) (observedToTwo Y) w t) J a δ w =
      prefixPenalty (fun t w => massDifference X Y w t) J a δ w := by
  have h (i : ℕ) := observed_mass (X:=X) (Y:=Y) (mesh_time_le_two J i) w
  simp only [prefixPenalty,h]

theorem observed_exceeds (J : ℕ) (C : ℝ) :
    massExceeds (observedToTwo X) (observedToTwo Y) 0 (prefixTime J 0) C =
      massExceeds X Y 0 (prefixTime J 0) C := by
  ext w
  constructor
  · rintro ⟨t,ht,hu⟩
    have h : t ≤ 2 := ht.2.trans (mesh_time_le_two J 0)
    exact ⟨t,ht,by simpa only [massDifference,observed_at h] using hu⟩
  · rintro ⟨t,ht,hu⟩
    have h : t ≤ 2 := ht.2.trans (mesh_time_le_two J 0)
    exact ⟨t,ht,by simpa only [massDifference,observed_at h] using hu⟩

theorem observed_clock_good :
    clockPrefixGood (fun t w => massDifference (observedToTwo X) (observedToTwo Y) w t)
      A J a δ C = clockPrefixGood (fun t w => massDifference X Y w t) A J a δ C := by
  simp only [clockPrefixGood,observed_penalty]

theorem observed_bias_good :
    biasPrefixGood (observedToTwo X) (observedToTwo Y) J k a δ C =
      biasPrefixGood X Y J k a δ C := by
  have h (i : ℕ) (w : Ω) := observed_height (Y:=Y) (J:=J) (k:=k) (i:=i)
    (mesh_time_le_two J i) w
  have hn (i : ℕ) := normalized_observed (X:=X) (Y:=Y) (mesh_time_le_two J i) squareTest
  simp only [biasPrefixGood,observed_exceeds,profileMoment,hn,h,observed_penalty]

theorem observed_physical_good :
    BiasPrefixScope.PhysicalGood (observedToTwo X) (observedToTwo Y) J k a δ C =
      BiasPrefixScope.PhysicalGood X Y J k a δ C := by
  have hn (i : ℕ) := normalized_observed (X:=X) (Y:=Y) (mesh_time_le_two J i) squareTest
  have hpos (w : Ω) : (∀ t ≤ 2, 0 < massDifference (observedToTwo X) (observedToTwo Y) w t) ↔
      ∀ t ≤ 2, 0 < massDifference X Y w t := by
    constructor
    · intro h t ht
      rw [← observed_mass ht]
      exact h t ht
    · intro h t ht
      rw [observed_mass ht]
      exact h t ht
  simp only [BiasPrefixScope.PhysicalGood,observed_bias_good,hn,hpos]

variable [m : MeasurableSpace Ω] {Q : Measure Ω} {F : Filtration ℝ≥0 m}

theorem observed_fourth {D : ℝ≥0∞} {e : ℝ}
    (h : SegmentFourthInput Q F Y A J k c K e D) :
    SegmentFourthInput Q F (observedToTwo Y) A J k c K e D := by
  simpa only [SegmentFourthInput,observed_factor] using h

theorem observed_heat_input (h : NormalizedHeatInput Q F X Y) :
    NormalizedHeatInput Q F (observedToTwo X) (observedToTwo Y) := by
  intro s t hst ht G hG f hf
  rw [normalized_observed ht,normalized_observed (hst.le.trans ht)]
  exact h s t hst ht G hG f hf

end Unified.DotTakeover.Segment
