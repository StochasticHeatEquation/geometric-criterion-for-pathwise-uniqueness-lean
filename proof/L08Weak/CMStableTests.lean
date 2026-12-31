import L08Weak.CMFieldCore

/-! Read the unit-interval marked tests and the scalar driver from the same
compensated PRM as the weak equation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace DotCM.Mix
open Unified.Theory15.AfterCut SHEUnified.Group11

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {α : Stable.Index}
open DotCMCompact.SignedMild Unified.Mild Unified.Gaussian Unified.Stable
open scoped BoundedContinuousFunction
variable {q γ a : ℝ} {S : Kernel Ω Source.Z} {X : Paths.Process Ω} {u : Paths.Field Ω}
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {D : MarkedPRM α P F}

theorem signed_tests (d : FieldCore P F α.val γ X u H)
    (hs : FiniteCharge P S q)
    (hw : WeakSigned D H X 0 (finiteVersion S)) :
    ∀ {v : ℝ≥0}, v ≤ 1 → ∀ {φ}, IsTest φ →
      ∃ I, Compensated D (Source.marked H 1 (block 0 v φ)) I ∧
        ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (0:ℝ) (v:ℝ)) volume ∧
          pair (X v ω) φ = 1/2 * (∫ y in Ioc (0:ℝ) (v:ℝ), drift X φ ω y)
            + (I 1 ω + ∫ z, block 0 v φ z ∂S ω) := by
  intro v hv φ hφ
  obtain ⟨I,hI,ht⟩ := hw φ hφ
  refine ⟨_,tested_block hI (s:=0) (show (0:ℝ≥0) ≤ v from bot_le),?_⟩
  filter_upwards [d.cadlag,ht,version_eq hs,d.zero] with ω hc hω he h₀
  have h := hω v hv
  have hi := hω 0 bot_le
  have hz : drift (0 : Paths.Process Ω) φ ω = 0 := by
    ext
    simp [drift,pair]
  have hz' : pair 0 φ = 0 := by simp [pair]
  have hI₀ : I 0 ω = 0 := by
    simpa [h₀,pair,sourceTest,block] using hi.symm
  rw [sourceTest,he] at h
  simp only [hz,hz',Pi.zero_apply,sub_zero,add_assoc] at h
  refine ⟨drift_integrable hc hφ v,?_⟩
  simp only [min_eq_left hv,min_eq_left (show (0:ℝ≥0) ≤ 1 from bot_le),hI₀,sub_zero]
  exact h

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem signed_jump_driver {J : ℝ≥0 → Ω → ℝ}
    (h : Compensated D (testedMark H (fun _ => 1)) J) :
    Compensated D (markedSlice (fun ω t y => H t ω y) 0 1 univ) J := by
  simpa only [testedMark,testedCoeff,one_mul] using h

end DotCM.Mix
#check @DotCM.Mix.signed_tests
#print axioms DotCM.Mix.signed_tests
#check @DotCM.Mix.signed_jump_driver
#print axioms DotCM.Mix.signed_jump_driver
