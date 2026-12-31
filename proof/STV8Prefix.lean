import STV8Edits
import Unified.L15Boundary.OneCut
import Unified.Local16.RegBoundsActual

/-! Project the size-biased tube to a shorter observed prefix on the
ordinary deterministic reference space. This avoids extending an
edited mass martingale beyond physical time two. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L L' : Measure E}
    {f g : Reader E} {α γ ξ x : ℝ} {U : Set ℝ}
open SHEUnified.PairFive.Restart
open Group17.StableArray (futureArray)
variable {A : Set Ω} {t : ℝ≥0} {X : Paths.Process Ω} {θ η : Ω → Ω} {N : Ω → E}
    {μ : State} {p : Paths.Field Ω}
open SHEUnified.PairFive.Repair
variable {J : ℕ} {q H c C K k R d : ℝ} {u : ℝ≥0}

def front (J : ℕ) (H R : ℝ) (u : ℝ≥0) := tube diff diff (floorAt J H R) R u
def frontPay (J : ℕ) (H R : ℝ) (u : ℝ≥0) := (front J H R u).indicator (diff u)

theorem front_meas (J : ℕ) (H R : ℝ) (u : ℝ≥0) : MeasurableSet (front J H R u) := by
  let f := floorAt J H R
  have e : front J H R u =
      ({ω | ∃ t ≤ u, diff t ω < f t} ∪ {ω | ∃ t ≤ u, R < diff t ω})ᶜ := by
    ext ω
    simp only [front,tube,mem_ofPred_eq,mem_compl_iff,mem_union,not_or,not_exists,not_and,not_lt]
    constructor
    · exact fun h => ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩
    · exact fun h t ht => ⟨h.1 t ht,h.2 t ht⟩
  rw [e]
  refine MeasurableSet.compl (MeasurableSet.union ?_ ?_)
  · exact raw_hit diff (fun t _ => f t)
      (fun t _ => diff_meas t) (fun _ _ => measurable_const) diff_rc
      (fun _ _ => (floor_cont J H R).continuousWithinAt)
  · exact raw_hit (fun _ _ => R) diff (fun _ _ => measurable_const) (fun t _ => diff_meas t)
      (fun _ _ => continuousWithinAt_const) diff_rc

theorem frontPay_meas (J : ℕ) (H R : ℝ) (u : ℝ≥0) : Measurable (frontPay J H R u) :=
  (diff_meas u).indicator (front_meas J H R u)

theorem project_weight [F.IsComplete P] {Z : Ω → Pair} {M : Measure Pair}
    (hz : MeasurePreserving Z P M) (hm : Martingale (process Z) F P)
    (hn : 0 ≤ᵐ[P] process Z 2) (hd : 0 < d)
    (hu : u ≤ last J) (hu2 : u ≤ 2)
    (hg : 3/4 ≤ (massBias M (diff 2) d).real (event J H R)) :
    3*d/4 ≤ ∫ p, frontPay J H R u p ∂M := by
  have hv : 0 ≤ᵐ[M] diff 2 := by
    rw [← hz.map_eq]
    exact (ae_map_iff hz.measurable.aemeasurable (measurableSet_le measurable_const
      (diff_meas 2))).2 hn
  have he := event_meas J H R
  have me := front_meas J H R u
  have hr : RC P (process Z) u := ae_of_all _ fun w t _ => diff_rc (Z w) t
  have ha : MeasurableSet[F u] (Z ⁻¹' front J H R u) :=
    tube_meas hm hm.supermartingale hr hr (floor_cont J H R) R
  have sub : event J H R ⊆ front J H R u := fun _ h t ht => h t (ht.trans hu)
  refine (weighted_lower hd (diff_meas 2) hv he hg).trans ?_
  rw [← hz.map_eq,integral_map hz.measurable.aemeasurable
    ((diff_meas 2).indicator he).aestronglyMeasurable,
    integral_map hz.measurable.aemeasurable (frontPay_meas J H R u).aestronglyMeasurable]
  have e (S : Set Pair) (r : ℝ≥0) :
      (fun w => S.indicator (diff r) (Z w)) = (Z ⁻¹' S).indicator (process Z r) := by
    funext w
    by_cases h : Z w ∈ S <;> simp [Set.indicator,h,process]
  unfold frontPay
  rw [e,e,integral_indicator (hz.measurable he),integral_indicator (hz.measurable me),
    hm.setIntegral_eq hu2 ha]
  exact setIntegral_mono_set (hm.integrable 2).integrableOn (ae_restrict_of_ae hn)
    (Eventually.of_forall fun _ h => sub h)

theorem reference_prefix {D : Branch E} (hr : Realizes D α γ) (hf : D ξ U L f)
    {μ ν : State} {π : Measure ℝ} (hs : admissibleStart c C (scaling α γ) J μ ν d π)
    (hu : u ≤ last J) (hu2 : u ≤ 2) (hg : BiasedTube L f μ ν d J H R) :
    3*d/4 ≤ ∫ p, frontPay J H R u p ∂(L.map (readPair f μ ν)) := by
  obtain ⟨mf,b,S,Z,N,_,_,hn,hx⟩ := hr ξ U L f hf
  have mx := (regularized_bounds (L:=Z) (hx μ) le_rfl).1.heat.martingale
  have my := (regularized_bounds (L:=Z) (hx ν) le_rfl).1.heat.martingale
  have hm : MeasurePreserving (readPair f μ ν ∘ N) S.P (L.map (readPair f μ ν)) :=
    ⟨(pair_meas mf _ _).comp hn.measurable,by
      rw [← Measure.map_map (pair_meas mf _ _) hn.measurable,hn.map_eq]⟩
  refine project_weight hm (mx.sub my) ?_ hs.1 hu hu2 hg
  have ho := pathwise_order (d:=Z) (b:=b) (hx ν) (hx μ) (start_order hs)
  filter_upwards [ho] with w hw
  apply sub_nonneg.mpr
  apply NNReal.coe_le_coe.mpr
  rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
  exact hw 2 univ

end DS5.Success.V8
#print axioms DS5.Success.V8.reference_prefix
