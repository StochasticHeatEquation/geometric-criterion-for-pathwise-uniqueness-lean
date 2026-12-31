import Unified.L15Boundary.KernelAddition
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Finite vectors of set masses determine a random finite measure.
The ambient measurable structure is the evaluation structure used by the
physical kernel. There is no change to a weak-topology Borel instance. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ

variable {i : Option Stable.Index} {α γ b t L : ℝ}
    {K : Unified.Local17.Physical.Law} {ν δ : FM}

abbrev Region := { A : Set ℝ // MeasurableSet A }

def readings (ν : FM) (A : Region) : ℝ := ν.toMeasure.real A.1

theorem readings_meas : Measurable readings := by
  apply measurable_pi_lambda
  intro A
  exact ((Measure.measurable_coe A.2).comp
    (measurable_subtypeVal : Measurable (fun ν : FM => ν.toMeasure))).ennreal_toReal

theorem readings_add (ν δ : FM) : readings (ν+δ) = readings ν + readings δ := by
  funext A
  change (ν.toMeasure A.1 + δ.toMeasure A.1).toReal =
      (ν.toMeasure A.1).toReal + (δ.toMeasure A.1).toReal
  exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

theorem readings_determine {μ π : Measure FM}
    (same : μ.map readings = π.map readings) : μ = π := by
  have mr : Measurable[MeasurableSpace.comap readings inferInstance] readings := Measurable.of_comap_le le_rfl
  have mt : Measurable[MeasurableSpace.comap readings inferInstance] (fun ν : FM => ν.toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have e : (fun ν : FM => ν.toMeasure A) =
        fun ν => ENNReal.ofReal (readings ν ⟨A,hA⟩) := by
      funext ν
      exact (ENNReal.ofReal_toReal (measure_ne_top ν.toMeasure A)).symm
    rw [e]
    exact ((measurable_pi_apply (⟨A,hA⟩ : Region)).comp mr).ennreal_ofReal
  have mi : Measurable[MeasurableSpace.comap readings inferInstance] (id : FM → FM) := mt.subtype_mk
  apply Measure.ext
  intro A hA
  obtain ⟨B,hB,e⟩ := mi hA
  change readings ⁻¹' B = A at e
  rw [← e,← Measure.map_apply readings_meas hB,same,Measure.map_apply readings_meas hB]

def finiteRead (I : Finset Region) (ν : FM) : I → ℝ := I.restrict (readings ν)

theorem finiteRead_meas (I : Finset Region) : Measurable (finiteRead I) :=
  (Finset.measurable_restrict I).comp readings_meas

theorem finiteRead_add (I : Finset Region) (ν δ : FM) :
    finiteRead I (ν+δ) = finiteRead I ν + finiteRead I δ := by
  unfold finiteRead
  rw [readings_add]
  rfl

theorem finiteRead_determine {μ π : Measure FM} [IsFiniteMeasure μ]
    (same : ∀ I : Finset Region, μ.map (finiteRead I) = π.map (finiteRead I)) : μ = π := by
  let family := fun I : Finset Region => μ.map (finiteRead I)
  have a : IsProjectiveLimit (α := fun _ : Region => ℝ) (μ.map readings) family := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) readings_meas]
    <;> rfl
  have b : IsProjectiveLimit (α := fun _ : Region => ℝ) (π.map readings) family := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) readings_meas]
    exact (same I).symm
  letI : ∀ I, IsFiniteMeasure (family I) := fun I => by unfold family; infer_instance
  exact readings_determine (a.unique b)

def characteristic (μ : Measure FM) (I : Finset Region) (L : StrongDual ℝ (I → ℝ)) : ℂ :=
  ∫ ν, Complex.exp ((L (finiteRead I ν) : ℂ) * Complex.I) ∂μ

theorem characteristic_eq (μ : Measure FM) (I : Finset Region) (L : StrongDual ℝ (I → ℝ)) :
    charFunDual (μ.map (finiteRead I)) L = characteristic μ I L := by
  rw [charFunDual_apply,integral_map (finiteRead_meas I).aemeasurable (by fun_prop)] <;> rfl

theorem characteristic_determine {μ π : Measure FM} [IsFiniteMeasure μ] [IsFiniteMeasure π]
    (same : ∀ (I : Finset Region) (L : StrongDual ℝ (I → ℝ)),
      characteristic μ I L = characteristic π I L) : μ = π := by
  apply finiteRead_determine
  intro I
  apply Measure.ext_of_charFunDual
  funext L
  rw [characteristic_eq,characteristic_eq,same]

end SHEUnified.BoundaryFive
