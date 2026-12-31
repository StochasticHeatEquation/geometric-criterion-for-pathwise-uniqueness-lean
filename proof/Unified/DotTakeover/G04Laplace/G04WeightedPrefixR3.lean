import Unified.DotTakeover.G04Laplace.G04WeightedClockR1
import Unified.DotTakeover.G04Laplace.G04WeightedArcR3
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.ArcTest

def weightedPre (X : ℝ≥0 → Iterate.Space) (R : ℝ) (f : ℝ →ᵇ ℝ) (s : ℝ) :=
  weightedPair R f (Function.leftLim X s.toNNReal) s.toNNReal

variable {α c R : ℝ} {W : Iterate.Family} {u : Profile} {X : ℝ≥0 → Iterate.Space}
    {r s E q : ℝ≥0} {μ ν : Iterate.Space} {l : List Hit}

/-- Scalar clock identity at every left limit inside the same deterministic
absorbing arc, with an arbitrary smooth backward heat test. -/
theorem weightedPre_arc (hw : GlobalLaw α c W) (hu : Segment W μ u r s)
    (hx : Piece W μ X r s) (hs : s ≤ E) (hR : (s:ℝ) < R)
    (hfuel : fuel α u (slab 0 E) < ∞) (f : ℝ →ᵇ ℝ) (hfn : ∀ x, 0 ≤ f x) :
    ∀ x ∈ Ioc (r:ℝ) (s:ℝ), weightedPre X R f x = weightedPair R f μ r -
      c * (weightedClock ((fuel α u).restrict (slab 0 E)) R f).real (Ioc (r:ℝ) x) := by
  intro x hx'
  lift x to ℝ≥0 using r.coe_nonneg.trans hx'.1.le
  have hx'' : x ∈ Ioc r s := ⟨hx'.1,hx'.2⟩
  have hu' : Segment W μ u r x := fun t ht => hu t ⟨ht.1,ht.2.trans hx''.2⟩
  rw [weightedPre,Real.toNNReal_coe,left_eq hw hx hx'',
    weighted_shift hw hu' hx''.1.le ((NNReal.coe_le_coe.mpr hx''.2).trans_lt hR) f,
    weightedClock_fuel_real hfuel (hx''.2.trans hs) f hfn]

/-- Transported scalar pairings form an exact finite-jump trace at every
prefix of the original stopped dual evolution. Its clock is weighted by
the physical backward test; its jumps retain the matching spatial test. -/
theorem Interlaced.weighted_prefix (h : Interlaced W u X E r μ l)
    (hw : GlobalLaw α c W) (hR : (q:ℝ) < R)
    (hfuel : fuel α u (slab 0 E) < ∞) (f : ℝ →ᵇ ℝ) (hfn : ∀ x, 0 ≤ f x)
    (hq : r ≤ q) (hqE : q ≤ E) :
    Trace (weightedClock ((fuel α u).restrict (slab 0 E)) R f) (weightedPre X R f) c
      q (weightedPair R f (X q) q) r (weightedPair R f μ r)
      ((l.filter fun i => decide (i.s ≤ (q:ℝ))).map (weightedHit R f)) := by
  induction h generalizing q with
  | @last r μ hr hu hx =>
    simp only [List.filter_nil,List.map_nil]
    refine Trace.last (by exact_mod_cast hq) ?_ ?_
    · have hx' : Piece W μ X r q := fun t ht => hx t ⟨ht.1,ht.2.le.trans hqE⟩
      have hu' : Segment W μ u r q := fun t ht => hu t ⟨ht.1,ht.2.trans hqE⟩
      exact weightedPre_arc hw hu' hx' hqE hR hfuel f hfn
    · have hu' : Segment W μ u r q := fun t ht => hu t ⟨ht.1,ht.2.trans hqE⟩
      rw [hx q ⟨hq,hqE⟩,
        weighted_shift hw hu' hq hR f,
        weightedClock_fuel_real hfuel hqE f hfn]
  | @step r s μ ν y z l hr hs hu hx hz ha tail ih =>
    rcases lt_or_ge q s with hqs|hsq
    · have hnil : (l.filter fun i => decide (i.s ≤ (q:ℝ))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        simp only [decide_eq_true_eq]
        exact not_le.mpr ((NNReal.coe_lt_coe.mpr hqs).trans (tail.marks i hi).1.1)
      rw [List.filter_cons_of_neg (by
        simp only [decide_eq_true_eq,weightedHit]
        exact not_le.mpr (NNReal.coe_lt_coe.mpr hqs)),hnil,List.map_nil]
      refine Trace.last (by exact_mod_cast hq) ?_ ?_
      · have hx' : Piece W μ X r q := fun t ht => hx t ⟨ht.1,ht.2.trans hqs⟩
        have hu' : Segment W μ u r q := fun t ht => hu t ⟨ht.1,ht.2.trans hqs.le⟩
        exact weightedPre_arc hw hu' hx' hqE hR hfuel f hfn
      · have hu' : Segment W μ u r q := fun t ht => hu t ⟨ht.1,ht.2.trans hqs.le⟩
        rw [hx q ⟨hq,hqs⟩,
          weighted_shift hw hu' hq hR f,
          weightedClock_fuel_real hfuel hqE f hfn]
    · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact_mod_cast hsq),List.map_cons]
      refine Trace.step (i:=weightedHit R f ⟨s,y,z⟩) (by exact_mod_cast hr)
        (by exact_mod_cast hsq) (weightedPre_arc hw hu hx hs ((NNReal.coe_le_coe.mpr hsq).trans_lt hR) hfuel f hfn) ?_
      have ht := ih hR hsq hqE
      have he : weightedPair R f ν s =
          weightedPre X R f (s:ℝ) + (weightedHit R f ⟨s,y,z⟩).z := by
        rw [weighted_atom ha hz R f]
        simp only [weightedPre,Real.toNNReal_coe,left_eq hw hx ⟨hr,le_rfl⟩,weightedHit,mul_comm z]
      rw [show (weightedHit R f ⟨s,y,z⟩).s = (s:ℝ) from rfl,← he]
      exact ht

end G04.Dual.ArcTest
#print axioms G04.Dual.ArcTest.weightedPre_arc
#print axioms G04.Dual.ArcTest.Interlaced.weighted_prefix
