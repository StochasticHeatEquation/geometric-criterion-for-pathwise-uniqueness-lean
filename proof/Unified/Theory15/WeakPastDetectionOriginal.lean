import Unified.Theory15.WeakPastDetectionIncrements
import Unified.Theory15.WeakPastDetectionInner

/-! The remaining ordered premise is the existence clause of the
original coupling at nonzero starts. Write the drivers and the equation
on the same space to exclude a common-driver ordered construction. -/
open MeasureTheory Filter Set SheTheorem Unified
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15 SHEUnified.Group19
universe v
variable {i : Option Stable.Index} {γ b : ℝ}

open Unified.Local18 Unified.Shift SHEClosed.Actual.Regularity in
def boundaryOriginalPairs (i : Option Stable.Index) (γ : ℝ) : Prop :=
  ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (X U Z : Paths.Process Ω) (x u z : Paths.Field Ω),
      (∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w) ∧
      Paths.PredictableField F.predictable z ∧ Paths.RepresentsLeft P Z z ∧
      match i with
      | none => ∃ A W V : WhiteNoise P F,
          Gaussian.WeakSolution A γ (ν+δ) X x ∧
          Gaussian.WeakSolution W γ ν U u ∧
          IndepFun (fun w B => W.value B w) (fun w B => V.value B w) P ∧
          ∃ hp : Paths.PredictableField F.predictable (amplitude 2 (2*γ) u z),
            WhiteEquationAt V δ Z (amplitude 2 (2*γ) u z) hp
      | some a => ∃ A D V : Stable.MarkedPRM a P F,
          Stable.LocalWeakSolution A γ (ν+δ) X x ∧
          Stable.LocalWeakSolution D γ ν U u ∧ IndepFun D.N V.N P ∧
          JumpEquationAt V δ Z (amplitude a.val (a.val * γ) u z)

theorem boundary_original_pairs_apply (pairs : boundaryOriginalPairs i γ) :
    boundaryIncrementPairs i γ := by
  intro ν δ hn hd
  obtain ⟨Ω,m,P,pr,F,ic,rc,X,U,Z,x,u,z,split,pz,lz,h⟩ := pairs ν δ hn hd
  cases i with
  | none =>
    obtain ⟨A,W,V,top,low,indep,eq⟩ := h
    exact ⟨Ω,m,P,pr,F,ic,rc,X,U,Z,⟨A,x,top⟩,⟨W,u,low⟩,split,
      ν,X,U,x,u,z,split,pz,lz,Or.inl ⟨rfl,A,W,V,top,low,indep,eq⟩⟩
  | some a =>
    obtain ⟨A,D,V,top,low,indep,eq⟩ := h
    exact ⟨Ω,m,P,pr,F,ic,rc,X,U,Z,⟨A,x,top⟩,⟨D,u,low⟩,split,
      ν,X,U,x,u,z,split,pz,lz,Or.inr ⟨a,rfl,A,D,V,top,low,indep,eq⟩⟩

theorem boundary_original_smoothing (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (pairs : boundaryOriginalPairs i γ)
    (localLaw : boundaryLocalTransport (orderedKernel.{v} i hg)
      (powerIndex (orderedAlpha i) γ) b) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    localSurvival K k b ∧ Smoothing (transition K k b) V (modulus Y cost (1/8)) ∧
      testSmoothing (transition K k b) (1/8) := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have windows := boundary_windows_from_increments hg (boundary_original_pairs_apply pairs) bi
  have compactLaw := boundary_compact_transport_of_local (ordered_actual.{v} hg) bi localLaw
  exact ⟨boundary_local_survival hg bi windows,(boundary_window_smoothing hg hb windows).2.2,
    boundary_ordered_test_smoothing hg bi compactLaw⟩

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u₀ : Paths.Field Ω} {T : ℝ}

set_option maxHeartbeats 3000000 in
theorem boundary_law_from_original_pairs (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (sol : BoundaryPower P F μ X u₀ (orderedKernel.{v} i hg) (orderedAlpha i) γ)
    (ht : 0 < T) (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (pairs : boundaryOriginalPairs i γ)
    (localLaw : boundaryLocalTransport (orderedKernel.{v} i hg)
      (powerIndex (orderedAlpha i) γ) b) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    Real.sqrt b < r ∧ ρ ∈ Ioo (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    ∃ Φ : FM → ℝ, Measurable Φ ∧ @Measurable FM ℝ (borel FM) inferInstance Φ ∧ Φ 0 = 0 ∧
      (∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν) ∧ (∀ ν, ν ≠ 0 → 0 < Φ ν) ∧
      (⨆ ν : State, Φ ν.val / wide ν.val) = 1 ∧ positiveBoxes Φ ∧
      (∃ D, 0 ≤ D ∧ spectralHolder Φ D (1/8)) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s Φ ν = s ^ ρ * Φ ν) ∧
      ∃ B : Ω → Measure ℝ, (∀ w, IsLocallyFiniteMeasure (B w)) ∧
        (∀ᵐ w ∂P, CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
        boundaryMeasuredLaw P F K μ X T B ∧
        ∀ B' : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧
          CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
            (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B' w)) →
          B =ᵐ[P] B' ∧ P.map B = P.map B' ∧ boundaryMeasuredLaw P F K μ X T B' := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  exact boundary_law_from_increments hg sol ht hb (boundary_original_pairs_apply pairs)
    (boundary_compact_transport_of_local (ordered_actual.{v} hg) bi localLaw)

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_original_pairs_apply
#print axioms Unified.Local17.Physical.boundary_original_pairs_apply
#check @Unified.Local17.Physical.boundary_original_smoothing
#print axioms Unified.Local17.Physical.boundary_original_smoothing
#check @Unified.Local17.Physical.boundary_law_from_original_pairs
#print axioms Unified.Local17.Physical.boundary_law_from_original_pairs
