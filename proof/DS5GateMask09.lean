import DS5GateSite09
import Unified.TailStableRisk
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

open SHEClosed.Actual (amplitude)

def cutX (C : Set Ω) (X : Paths.Process Ω) : Paths.Process Ω :=
  fun t => C.indicator (X t)
def cutU (C : Set Ω) (u : Paths.Field Ω) : Paths.Field Ω :=
  fun t => C.indicator (u t)

theorem initial_mask (h : MeasurableSet[F 0] C) {f : Ω × Point → ℝ}
    {I : ℝ≥0 → Ω → ℝ} (j : Compensated D f I) :
    Compensated D ((Prod.fst ⁻¹' C).indicator f) (fun t => C.indicator (I t)) := by
  have k := IsIntegral.mask (g:=f) j.isIntegral C
  rw [show C ×ˢ (univ : Set Point) = Prod.fst ⁻¹' C by ext; simp] at k
  apply k.compensated (Moments.mask_pred j.predictable h)
  intro T
  filter_upwards [j.localCost T] with z hz
  by_cases he : z ∈ C
  · simpa [spent,he] using hz
  simp [spent,he]

theorem cut_random_paths (h : MeasurableSet[F 0] C)
    (r : Shift.RandomPaths P F i.val g X u) :
    Shift.RandomPaths P F i.val (C.indicator g) (cutX C X) (cutU C u) := by
  refine ⟨fun t => (r.adapted t).indicator (F.mono (show (0:ℝ≥0) ≤ t from bot_le) _ h),
    ?_,?_,fun e => False.elim (i.property.2.ne e),?_,?_⟩
  · filter_upwards [r.initial] with z hz
    by_cases he : z ∈ C <;> simp [cutX,he,hz]
  · filter_upwards [r.cadlag] with z hz
    by_cases he : z ∈ C
    · simpa [cutX,he] using hz
    simp only [cutX,indicator_of_notMem he]
    exact IsCadlag.const
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have m : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ | p.1.2 ∈ C} :=
      measurable_fst (Moments.initial_event h)
    unfold Paths.PredictableField
    convert Measurable.indicator r.predictable m using 1
    funext p
    by_cases he : p.1.2 ∈ C <;> simp [cutU,he]
  filter_upwards [r.leftDensity] with z hz
  by_cases he : z.1 ∈ C
  · simpa [cutX,cutU,he] using hz
  simp [cutX,cutU,he,Paths.densityMeasure]
  unfold Function.leftLim
  split_ifs with h
  · rfl
  have lim (q : Filter ℝ≥0) (he : q ≠ ⊥) :
      q.limUnder (fun _ => (0 : State)) = 0 := by
    have : q.NeBot := ⟨he⟩
    exact tendsto_const_nhds.limUnder_eq
  rw [lim _ (fun k => h (Or.inl k))]
  rfl

theorem cut_random (a : Fixed i.val) (h : MeasurableSet[F 0] C)
    (sol : MarkedRandom D a γ g X u) :
    MarkedRandom D a γ (C.indicator g) (cutX C X) (cutU C u) := by
  refine ⟨sol.range,cut_random_paths h sol.data,?_⟩
  intro φ hp
  obtain ⟨I,hi,eq⟩ := sol.equation φ hp
  refine ⟨fun t => C.indicator (I t),?_,?_⟩
  · convert initial_mask h hi using 1
    funext p
    by_cases he : p.1 ∈ C <;> simp [markField,SHEClosed.Actual.amplitude,Fixed.scheme,cutU,he]
  filter_upwards [eq] with z hz
  by_cases he : z ∈ C
  · have d : Gaussian.drift (cutX C X) φ z = Gaussian.drift X φ z := by
      funext s; simp [Gaussian.drift,cutX,he]
    simpa [d,cutX,he] using hz
  have d : Gaussian.drift (cutX C X) φ z = fun _ => 0 := by
    funext s; simp [Gaussian.drift,cutX,he,pair]
  simp [d,cutX,he,pair]

theorem cut_preserved (h : MeasurableSet[F 0] C) (sh : Raise D ε θ) :
    ∀ᵐ z ∂P, θ z ∈ C ↔ z ∈ C := by
  filter_upwards [sh.past 0 C h,sh.fixed,sh.mark] with z hp hf hm
  by_cases he : z ∈ branch D ε
  · exact hp he (hm.2 he).1
  rw [hf he]

#print axioms initial_mask
#print axioms cut_random_paths
#print axioms cut_random
#print axioms cut_preserved
end DS5.Gate09
