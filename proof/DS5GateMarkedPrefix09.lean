import DS5GateMarkedMild09
import DS5GatePrefix09
import Unified.Local20.SignedStableMass14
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

open SHEUnified.Group11.Source (marked)
open OrderChain.StabilityB.Bridge
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
variable {R : Paths.Process Ω}
theorem mark_prefix {t : ℝ≥0} {φ : ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D (testedMark b (fun q => φ q.2)) I) :
    Compensated D (marked b 1 (block 0 t φ)) (fun s z => I (min t s) z) := by
  have h := hi.sub (hi.after t)
  convert h using 1
  · funext z
    change testedMark b (block 0 t φ) z = _
    by_cases ht : t < z.2.1
    · simp [testedMark,markedSlice,indicator,futureSet,ht,not_le.mpr ht,block,testedCoeff]
    by_cases h₀ : 0 < z.2.1
    · simp [testedMark,markedSlice,testedCoeff,indicator,futureSet,ht,h₀,le_of_not_gt ht,block]
    simp [testedMark,markedSlice,indicator,futureSet,ht,h₀]
  · ext s z
    simp

theorem marked_equation (weak : WeakSigned D b Y X S)
    (ha : ∀ᵐ ω ∂P, IsCadlag (fun t => R t ω))
    (sp : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), Y t z = X t z + R t z)
    {t : ℝ≥0} (ht : t ≤ 1) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∃ I, Compensated D (marked b 1 (block 0 t φ)) I ∧
      ∀ᵐ z ∂P, IntegrableOn (drift R φ z) (Ioc (0:ℝ) (t:ℝ)) volume ∧
        pair (R t z) φ = 1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), drift R φ z s)
          + (I 1 z + ∫ q, block 0 t φ q ∂(S z).toMeasure) := by
  obtain ⟨I,hi,hv⟩ := weak φ hφ
  refine ⟨_,mark_prefix hi,?_⟩
  filter_upwards [hv,ha,sp] with z hw hc he
  have dr : (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift Y φ z s - Gaussian.drift X φ z s) =
      ∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift R φ z s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h₀
    rw [Gaussian.drift,Gaussian.drift,Gaussian.drift,he _ ((Real.toNNReal_le_iff_le_coe.mpr h₀.2).trans ht),
      test_add (DotCM.Mix.second_test hφ),add_sub_cancel_left]
  refine ⟨SHEG14.SignedMild.drift_integrable hc hφ t,?_⟩
  have heq := hw t ht
  rw [he t ht,test_add hφ,add_sub_cancel_left,dr,sourceTest] at heq
  rw [heq,min_eq_left ht,add_assoc]

theorem marked_mass (p : Tail.Pred F b) (hf : ∀ᵐ z ∂P, Tail.clock i.val 0 1 b z ≠ ∞)
    (weak : WeakSigned D b Y X S)
    (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) :
    ∃ J, Compensated D (markedSlice (fun z s y => b s z y) 0 1 univ) J ∧
      ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), pair (Y t z) (fun _ => 1) - pair (X t z) (fun _ => 1) =
        J t z + (S z).toMeasure.real (Prod.fst ⁻¹' Ioc 0 t) := by
  obtain ⟨J,hi,h⟩ := stable_mass p hf hy hx weak
  refine ⟨J,?_,?_⟩
  · simpa only [testedMark,testedCoeff,one_mul] using hi
  filter_upwards [h] with z hz t ht
  rw [hz t ht,sourceTest,mass_charge]

#print axioms mark_prefix
#print axioms marked_equation
#print axioms marked_mass
end DS5.Gate09
