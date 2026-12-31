import L08Weak.CMWhiteTests
import CMActualDomain

/-! Obtain both original Walsh drivers, mass, mild identity and prefix
from a weak normalized source equation. -/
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

theorem white_equation (d : FieldCore P F 2 γ X u H)
    (hs : FiniteCharge P S q) (hb : supportedBox P S)
    (hw : WeakWhiteSigned (white_window W d.coeff d.clock) X 0 (finiteVersion S)) :
    ∃ (ι : Type) (_i : Countable ι) (β : HilbertBasis ι ℝ ℝ)
      (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space)
      (e : DifferenceEq P F 2 γ 1 S X u H J M),
      Tail.Walsh W β e.coeff e.clock J ∧
      Tail.Walsh W Conv.basis (Pair.heat_pred e.coeff 1)
        (Pair.heat_fin (by norm_num : (0:ℝ)<2) e.clock) M ∧
      Source.Prefix S P X 1 ((Source.WhiteData.through W e.coeff (equation_energy e)).noise 1) := by
  obtain ⟨A,hA,⟨β⟩⟩ := Tail.basis_exists ℝ
  let _ : Countable A := hA.to_subtype
  obtain ⟨J,hJ⟩ := Tail.walsh_exists β W d.coeff d.clock
  obtain ⟨M,hM⟩ := Tail.walsh_exists Conv.basis W (Pair.heat_pred d.coeff 1)
    (Pair.heat_fin (by norm_num : (0:ℝ)<2) d.clock)
  obtain ⟨N,hN,h⟩ := white_mild d.coeff d.clock d.cadlag (zero_cad P) d.zero
    (field_left d) d.square (version_support hs hb) (version_meas S) hw
  have hMN := cut_walsh (p:=d.coeff) (hf:=d.clock) hM hN
  have hmass := white_mass (white_window W d.coeff d.clock) d.cadlag (zero_cad P) hw
  have e : DifferenceEq P F 2 γ 1 S X u H J M := by
    refine ⟨d.adapted,d.cadlag,d.zero,d.pred,d.left,d.amplitude,d.coeff,d.clock,
      ?_,field_mild hs hMN h⟩
    intro t ht
    filter_upwards [signed_scalar hJ,hmass,version_mass hs] with ω h₁ h₂ h₃
    rw [h₁,← h₃,← h₂ t ht]
    exact (field_mass _).symm
  exact ⟨A,inferInstance,β,J,M,e,hJ,hM,signed_prefix d hs hw (equation_energy e)⟩

end DotCM.Mix
#check @DotCM.Mix.white_equation
#print axioms DotCM.Mix.white_equation
