import L08Weak.CMStableTests

/-! Obtain the mass and heat integrals and the truncated tests on the
actual compensated PRM without imposing a mild equation. -/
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

theorem stable_equation (d : FieldCore P F α.val γ X u H)
    (hs : FiniteCharge P S q) (hb : supportedBox P S)
    (hw : WeakSigned D H X 0 (finiteVersion S)) :
    ∃ (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space)
      (_e : DifferenceEq P F α.val γ 1 S X u H J M),
      Compensated D (markedSlice (fun ω t y => H t ω y) 0 1 univ) J ∧
      Tail.Jump Conv.basis D (Pair.heat 1 H) 0 1 univ M ∧
      ∀ {v : ℝ≥0}, v ≤ 1 → ∀ {φ}, IsTest φ →
        ∃ I, Compensated D (Source.marked H 1 (block 0 v φ)) I ∧
          ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (0:ℝ) (v:ℝ)) volume ∧
            pair (X v ω) φ = 1/2 * (∫ y in Ioc (0:ℝ) (v:ℝ), drift X φ ω y)
              + (I 1 ω + ∫ z, block 0 v φ z ∂S ω) := by
  obtain ⟨K,hop,hread⟩ := stable_operator d.coeff d.clock (version_meas S)
    d.cadlag (zero_cad P) hw
  obtain ⟨N,hN,h⟩ := stable_mild d.coeff d.clock d.cadlag (zero_cad P) d.zero
    (field_left d) d.square (version_support hs hb) hop hread
  obtain ⟨M,hM⟩ := Tail.jump_exists Conv.basis D (Pair.heat_pred d.coeff 1)
    MeasurableSet.univ (Pair.heat_fin (zero_lt_one.trans α.property.1) d.clock)
  have hMN := cut_jump d.coeff d.clock hM hN
  obtain ⟨J,hJ,hmass⟩ := stable_mass d.coeff d.clock d.cadlag (zero_cad P) hw
  have e : DifferenceEq P F α.val γ 1 S X u H J M := by
    refine ⟨d.adapted,d.cadlag,d.zero,d.pred,d.left,d.amplitude,d.coeff,d.clock,
      ?_,field_mild hs hMN h⟩
    intro t ht
    filter_upwards [hmass,version_mass hs] with ω h₂ h₃
    rw [← h₃,← h₂ t ht]
    exact (field_mass _).symm
  exact ⟨J,M,e,signed_jump_driver hJ,hM,signed_tests d hs hw⟩

end DotCM.Mix
#check @DotCM.Mix.stable_equation
#print axioms DotCM.Mix.stable_equation
