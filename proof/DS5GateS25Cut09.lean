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

open DS5.Box DS5.Freeze DS5.Accepted
open SHEUnified.Group22.PathReader (leftDensity)

theorem cut_first (D : MarkedPRM i P F) (ε ξ γ : ℝ)
    (l : Shift.RandomPaths P F i.val g X u) {Y : Paths.Process Ω}
    (he : ∀ᵐ z ∂P, z ∈ C → ∀ t, X t z = Y t z) :
    Mass.marked D ε ξ γ (cutU C u) =ᵐ[P] C.indicator (Mass.marked D ε ξ γ (leftDensity Y)) := by
  let W := markBox i ε
  filter_upwards [actual_site D ε l,he] with z hz h
  by_cases hc : z ∈ C
  · rw [indicator_of_mem hc]
    unfold Mass.marked
    by_cases hp : z ∈ present D W
    · have eq : cutU C u (τ D W z) z (loc D W z) =
          leftDensity Y (τ D W z) z (loc D W z) := by
        rw [cutU,indicator_of_mem hc,hz hp,leftDensity,leftDensity]
        rw [show (fun t => X t z) = (fun t => Y t z) from funext (h hc)]
      simp only [actualMass,First.read,indicator_of_mem (show z ∈ present D (markBox i ε) from hp)]
      unfold valAt lifted fld
      unfold τ loc W at eq
      rw [eq]
    change z ∉ present D (markBox i ε) at hp
    simp [actualMass,First.read,hp]
  rw [indicator_of_notMem hc]
  simp [Mass.marked,mass_formula,Moments.firstSource,cutU,hc,Moments.amp]

theorem cut_read (D : MarkedPRM i P F) (ε ξ γ : ℝ)
    (l : Shift.RandomPaths P F i.val g X u) {g' : Ω → State}
    (he : ∀ᵐ z ∂P, z ∈ C → ∀ t, X t z = (f (g' z,fullArray D .all z)).val t) :
    Mass.marked D ε ξ γ (cutU C u) =ᵐ[P]
      C.indicator (Mass.marked D ε ξ γ (rule (read f) g' (fullArray D .all))) := by
  rw [read_eq]
  exact cut_first D ε ξ γ l he

theorem cut_moment {V : Ω → Measure XY} {q c B : ℝ} (hq : 1 < q) (mV : Measurable V)
    (support : ∀ᵐ z ∂P, ∀ᵐ p ∂V z, p ∈ Mass.B)
    (fin : ∀ᵐ z ∂P, IsFiniteMeasure (V z))
    (src : Mass.Bounds P F q c B (fun z => (V z).real Mass.B))
    {edit : Ω → Measure XY} (m : Measurable edit)
    (he : edit =ᵐ[P] C.indicator V) :
    DotCM.Mix.supportedBox P (boxed edit m) ∧
    (∀ᵐ z ∂P, z ∈ C → (boxed edit m z).real univ = (V z).real Mass.B) ∧
    (∫⁻ z, boxed edit m z univ ^ q ∂P) < ∞ := by
  obtain ⟨supp,eq,mom⟩ := boxed_source mV support fin hq src
  refine ⟨?_,?_,lt_of_le_of_lt (lintegral_mono_ae ?_) mom⟩
  · filter_upwards [supp,he] with z hz h
    change ∀ᵐ p ∂edit z, _
    rw [h]
    by_cases hc : z ∈ C
    · rw [indicator_of_mem hc]; exact hz
    simp [hc]
  · filter_upwards [eq,he] with z hz h hc
    change (edit z).real univ = _
    rw [h,indicator_of_mem hc]
    exact hz
  filter_upwards [he] with z h
  change edit z univ ^ q ≤ V z univ ^ q
  apply ENNReal.rpow_le_rpow _ (zero_lt_one.trans hq).le
  rw [h]
  by_cases hc : z ∈ C <;> simp [hc]

#print axioms cut_first
#print axioms cut_read
#print axioms cut_moment
end DS5.Gate09
