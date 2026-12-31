import DS5GateMask09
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

open Unified.Local16.ClockRoot

theorem cut_readable (h : MeasurableSet[F 0] C) (read : Readable P F g u)
    (pr : Paths.PredictableField F.predictable (cutU C u)) :
    Readable P F (C.indicator g) (cutU C u) := by
  refine ⟨read.past.indicator h,pr,?_,?_⟩
  · intro T
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun z => ?_) (lt_top_iff_ne_top.mpr (read.finite T)))
    by_cases hz : z ∈ C
    · rw [show realField (cutU C u) z = realField u z by
        funext p; simp [realField,cutU,hz]]
    rw [show realField (cutU C u) z = 0 by funext p; simp [realField,cutU,hz]]
    simp
  intro T
  filter_upwards [read.localOne T] with z hz
  by_cases he : z ∈ C
  · rw [show Conv.field T (cutU C u) z = Conv.field T u z by
      funext p; simp [Conv.field,cutU,he]]
    exact hz
  rw [show Conv.field T (cutU C u) z = 0 by funext p; simp [Conv.field,cutU,he]]
  exact integrable_zero _ _ _

theorem cut_diff (a : Fixed i.val) (sol : MarkedRandom D a γ g X u)
    (read : Readable P F g u) (he : 0 < ε) (ha : spaceBox ⊆ a.A) (sh : Raise D ε θ)
    (me : MeasurableSet[F 0] C) :
    JumpDiff D a γ ε (C.indicator g) (cutX C X) (cutU C u) θ :=
  same_marked a (cut_random a me sol)
    (cut_readable me read (cut_random_paths me sol.data).predictable) he ha sh

theorem cut_order (sh : Raise D ε θ) (me : MeasurableSet[F 0] C)
    (ord : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (X t (θ z)).toMeasure) :
    ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (cutX C X t z).toMeasure ≤ (cutX C X t (θ z)).toMeasure := by
  filter_upwards [ord,cut_preserved me sh] with z hz he t ht
  by_cases hc : z ∈ C
  · simpa [cutX,hc,he] using hz t ht
  simp [cutX,hc,he]

#print axioms cut_readable
#print axioms cut_diff
#print axioms cut_order
end DS5.Gate09
