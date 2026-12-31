import Unified.Local18.FocusVariation

/-! Heat mean of the actual ordered gap. Only fixed-time almost sure
order is used. The gap need not itself solve the equation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Local18.Reuse17.Physical
open scoped NNReal ENNReal BoundedContinuousFunction

open Unified.Local18.Focus
namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

variable {T : ℝ≥0} {r : ℝ} {A : Set ℝ}


variable {b D : ℝ}
variable {ν η : FM} {Y : Paths.Process Ω}

theorem variation_of_sum (e : (μ : Measure ℝ) = (η : Measure ℝ) + (ν : Measure ℝ)) :
    variationState μ ν = η := by
  apply Subtype.ext
  change ((μ : Measure ℝ).toSignedMeasure - (ν : Measure ℝ).toSignedMeasure).totalVariation = _
  rw [Measure.toSignedMeasure_congr e,Measure.toSignedMeasure_add,add_sub_cancel_right,
    SignedMeasure.totalVariation_eq_variation,Measure.variation_toSignedMeasure]
  rfl

theorem ordered_sum (h : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) :
    (μ : Measure ℝ) = (variationState μ ν : Measure ℝ) + (ν : Measure ℝ) := by
  let δ : FM := ⟨(μ : Measure ℝ) - (ν : Measure ℝ),inferInstance⟩
  have e : (μ : Measure ℝ) = (δ : Measure ℝ) + (ν : Measure ℝ) :=
    (Measure.sub_add_cancel_of_le h).symm
  rw [variation_of_sum e]
  exact e

theorem ordered_focus (h : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) (b k x : ℝ) :
    variationState (focus b k x μ) (focus b k x ν) = focus b k x (variationState μ ν) := by
  apply variation_of_sum
  change zoomLaw μ b k x = zoomLaw (variationState μ ν) b k x + zoomLaw ν b k x
  unfold zoomLaw
  rw [ordered_sum h,Measure.map_add _ _ (by fun_prop),smul_add]

theorem ordered_heat_law (hx : HeatLaw P μ X) (hy : HeatLaw P ν Y)
    (h₀ : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (ord : ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    HeatLaw P (variationState μ ν) (fun t ω => variationState (X t ω) (Y t ω)) := by
  intro T ht
  obtain ⟨mx,ex⟩ := hx T ht
  obtain ⟨my,ey⟩ := hy T ht
  let δ := variationState μ ν
  let Z := fun ω => variationState (X T ω) (Y T ω)
  have mz : Measurable Z := variationMeas mx my
  have ht' := NNReal.coe_pos.mpr ht
  have e : (fun z => ENNReal.ofReal (evolve μ T z)) =
      (fun z => ENNReal.ofReal (evolve δ T z)) + (fun z => ENNReal.ofReal (evolve ν T z)) := by
    funext z
    rw [Pi.add_apply,← ENNReal.ofReal_add (nonneg ..) (nonneg ..)]
    change (ENNReal.ofReal (∫ x, heatKernel T (z-x) ∂(μ : Measure ℝ))) = _
    rw [ordered_sum h₀,integral_add_measure (slice_integrable δ ht' z) (slice_integrable ν ht' z)]
    rfl
  rw [e,withDensity_add_left (Mild.evolve_bounded δ ht').1.measurable.ennreal_ofReal,
    ← ey] at ex
  have fin : IsFiniteMeasure (P.bind fun ω => (Y T ω : Measure ℝ)) := by
    rw [ey]
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable ν ht') (ae_of_all _ (nonneg _ _))]
    exact ENNReal.ofReal_ne_top
  refine ⟨mz,?_⟩
  ext A ha
  have mY : Measurable (fun ω => (Y T ω : Measure ℝ)) := my.subtypeVal
  have mX : Measurable (fun ω => (X T ω : Measure ℝ)) := mx.subtypeVal
  have mZ : Measurable (fun ω => (Z ω : Measure ℝ)) := mz.subtypeVal
  have ea := congrArg (fun m : Measure ℝ => m A) ex
  change _ = (volume.withDensity (fun z => ENNReal.ofReal (evolve δ T z))) A +
    (P.bind fun ω => (Y T ω : Measure ℝ)) A at ea
  rw [← ENNReal.add_left_inj (measure_ne_top (P.bind fun ω => (Y T ω : Measure ℝ)) A),
    ← ea,Measure.bind_apply ha mX.aemeasurable,
    Measure.bind_apply ha mZ.aemeasurable,Measure.bind_apply ha mY.aemeasurable,
    ← lintegral_add_left (show Measurable (fun ω => (Z ω : Measure ℝ) A) from
      (Measure.measurable_coe ha).comp mZ)]
  apply lintegral_congr_ae
  filter_upwards [ord T ht] with ω hw
  exact (congrArg (fun m : Measure ℝ => m A) (ordered_sum hw)).symm

end Unified.Local18
