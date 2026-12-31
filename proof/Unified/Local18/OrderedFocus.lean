import Unified.Local18.OrderedHeat

/-! The output distance is computed from the variation of the two
focused outputs. The identity ratio uses only the initial states. -/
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

theorem focus_one (μ : FM) (k : ℝ) : focus 1 k 0 μ = μ := by
  apply Subtype.ext
  change zoomLaw μ 1 k 0 = (μ : Measure ℝ)
  simp [zoomLaw,show (fun z : ℝ => z) = id from rfl]

theorem focus_drift_closed [IsProbabilityMeasure P] (h : HeatLaw P μ X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (hb : b ∈ Ioc (0:ℝ) 1) (hD : 0 < D) (k : ℝ) :
    (∫ ω, (∫ y, heatKernel D y ∂(focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)) ∂P) =
      b^(-k) * ∫ x, heatKernel (1+(D-1)*b) x ∂(μ : Measure ℝ) := by
  rcases hb.2.eq_or_lt with rfl|lt
  · simp only [sub_self,Real.toNNReal_zero,focus_one,Real.one_rpow,one_mul,mul_one,
      show 1+(D-1) = D by ring]
    trans ∫ _ω, (∫ x, heatKernel D x ∂(μ : Measure ℝ)) ∂P
    · apply integral_congr_ae
      filter_upwards [init] with ω hw
      rw [hw]
    simp
  exact focus_drift h ⟨hb.1,lt⟩ hD k

theorem ordered_focus_means (hx : HeatLaw P μ X) (hy : HeatLaw P ν Y)
    (h₀ : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (ord : ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hb : b ∈ Ioo (0:ℝ) 1) (hD : 0 < D) (k : ℝ) :
    let Z := fun ω => (variationState (focus b k 0 (X (1-b).toNNReal ω))
      (focus b k 0 (Y (1-b).toNNReal ω)) : Measure ℝ)
    (∫ ω, (∫ y, heatKernel D y ∂Z ω) ∂P) =
      b^(-k) * ∫ x, heatKernel (1+(D-1)*b) x ∂(variationState μ ν : Measure ℝ) ∧
    ∀ R : ℝ, (∫ ω, (∫ y in {y : ℝ | R < |y|}, heatKernel D y ∂Z ω) ∂P) =
      b^(-k) * ∫ x, (∫ z in {z : ℝ | R * Real.sqrt b < |z|},
        heatKernel (1-b) (z-x) * heatKernel (D*b) z) ∂(variationState μ ν : Measure ℝ) := by
  have g := ordered_heat_law hx hy h₀ ord
  have ht := Real.toNNReal_pos.mpr (sub_pos.mpr hb.2)
  constructor
  · refine Eq.trans ?_ (focus_drift g hb hD k)
    apply integral_congr_ae
    filter_upwards [ord _ ht] with ω hw
    rw [ordered_focus hw]
  intro R
  refine Eq.trans ?_ (focus_tail g hb hD k R).2
  apply integral_congr_ae
  filter_upwards [ord _ ht] with ω hw
  rw [ordered_focus hw]

end Unified.Local18
