import L08Weak.CMCutJump
import L08Compact.SignedSourceV8_14

/-! Turn an almost surely finite kernel into the source in the signed mild theorem.
Only the exceptional, nonfinite fibres are changed. -/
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

def finiteVersion (S : Kernel Ω Source.Z) (ω : Ω) : FiniteMeasure Source.Z :=
  if h : S ω univ < ∞ then ⟨S ω,⟨h⟩⟩ else 0

theorem version_eq (hs : FiniteCharge P S q) :
    ∀ᵐ ω ∂P, (finiteVersion S ω).toMeasure = S ω := by
  filter_upwards [hs.finite] with ω hω
  simp [finiteVersion,measure_lt_top (S ω) univ]

theorem version_meas (S : Kernel Ω Source.Z) :
    Measurable (fun ω => (finiteVersion S ω).toMeasure) := by
  have hm : MeasurableSet {ω | S ω univ < ∞} :=
    measurableSet_lt (Kernel.measurable_coe _ MeasurableSet.univ) measurable_const
  have he : (fun ω => (finiteVersion S ω).toMeasure) =
      {ω | S ω univ < ∞}.indicator (fun ω => S ω) := by
    funext ω
    by_cases h : S ω univ < ∞ <;> simp [finiteVersion,h,indicator]
  rw [he]
  exact S.measurable.indicator hm

theorem version_support (hs : FiniteCharge P S q) (hb : supportedBox P S) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(finiteVersion S ω).toMeasure, 0 < z.1 := by
  filter_upwards [version_eq hs,hb] with ω hω h
  rw [hω]
  exact h.mono fun _ h' => h'.1.1

theorem version_mass (hs : FiniteCharge P S q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sourceTest (finiteVersion S) (block 0 t (fun _ => 1)) ω =
      (S ω).real (Prod.fst ⁻¹' Ioc 0 t) := by
  filter_upwards [version_eq hs] with ω hω t
  rw [sourceTest,hω]
  have he : block 0 t (fun _ => 1) = (Prod.fst ⁻¹' Ioc 0 t : Set Source.Z).indicator
      (fun _ => (1:ℝ)) := by
    ext z
    simp [block,indicator]
  rw [he,integral_indicator (measurable_fst measurableSet_Ioc)]
  simp

end DotCM.Mix
#check @DotCM.Mix.version_eq
#print axioms DotCM.Mix.version_eq
#check @DotCM.Mix.version_meas
#print axioms DotCM.Mix.version_meas
#check @DotCM.Mix.version_support
#print axioms DotCM.Mix.version_support
#check @DotCM.Mix.version_mass
#print axioms DotCM.Mix.version_mass
