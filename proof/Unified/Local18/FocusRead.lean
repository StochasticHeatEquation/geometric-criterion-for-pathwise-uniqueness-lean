import Unified.Local18.BorelMean

/-! The five declarations in Focus are reproduced from CriticalGeometry
24c8b2aa (SignedIdentity, CriticalZoom, Replacement, CriticalBridge). -/
open MeasureTheory Set Unified SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local18.Focus

noncomputable def zoomLaw (ν : Measure ℝ) (h k x : ℝ) :=
  ENNReal.ofReal (h ^ (-k-1/2)) • ν.map (fun z => (z-x)/Real.sqrt h)

noncomputable def zoomState (ν : FiniteMeasure ℝ) (h k x : ℝ) : FiniteMeasure ℝ :=
  ⟨zoomLaw ν h k x,by
    refine ⟨?_⟩
    rw [zoomLaw,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

noncomputable def focus (s k x : ℝ) (ν : FiniteMeasure ℝ) := zoomState ν s k x

theorem heatScale {h : ℝ} (hh : 0 < h) (y : ℝ) :
    heatKernel 1 (y / Real.sqrt h) = Real.sqrt h * heatKernel h y := by
  simp only [heatKernel, ite_eq_left hh, ite_eq_left zero_lt_one, mul_one,
    div_pow, Real.sq_sqrt hh.le, Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity)]
  rw [show -(y ^ 2 / h) / 2 = -(y ^ 2) / (2 * h) by ring]
  have hs := (Real.sqrt_pos.mpr hh).ne'
  field_simp

theorem heatZoomKernel {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (x y z : ℝ) :
    heatKernel r (y - (z-x)/Real.sqrt h) =
      Real.sqrt h * heatKernel (h*r) (x+Real.sqrt h*y-z) := by
  have t := heatScale (mul_pos hh hr) (x+Real.sqrt h*y-z)
  rw [Real.sqrt_mul hh.le,mul_assoc,show (x+Real.sqrt h*y-z)/(Real.sqrt h*Real.sqrt r) =
    (y - (z-x)/Real.sqrt h)/Real.sqrt r by field_simp; ring,heatScale hr] at t
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hr).ne' (by rw [t]; ring)

end Unified.Local18.Focus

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

theorem focus_read (η : FM) (hb : 0 < b) (hD : 0 < D) (k : ℝ)
    (ha : MeasurableSet A) :
    (∫ y in A, heatKernel D y ∂(focus b k 0 η : Measure ℝ)) =
      b^(-k) * ∫ z, ((fun z : ℝ => z / Real.sqrt b) ⁻¹' A).indicator
        (heatKernel (D*b)) z ∂(η : Measure ℝ) := by
  rw [← integral_indicator ha]
  change (∫ y, A.indicator (heatKernel D) y ∂zoomLaw η b k 0) = _
  rw [zoomLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (by fun_prop) ((continuous_heatKernel hD).measurable.indicator ha).aestronglyMeasurable]
  have scale (z : ℝ) : A.indicator (heatKernel D) ((z-0)/Real.sqrt b) =
      Real.sqrt b * ((fun z : ℝ => z / Real.sqrt b) ⁻¹' A).indicator (heatKernel (D*b)) z := by
    rw [sub_zero]
    by_cases hz : z / Real.sqrt b ∈ A
    · rw [indicator_of_mem hz,indicator_of_mem (show z ∈ (fun z : ℝ => z / Real.sqrt b) ⁻¹' A from hz)]
      simpa only [zero_sub,sub_zero,mul_zero,add_zero,heatKernel_neg,mul_comm b D] using
        heatZoomKernel hb hD 0 0 z
    · rw [indicator_of_notMem hz,indicator_of_notMem
        (show z ∉ (fun z : ℝ => z / Real.sqrt b) ⁻¹' A from hz),mul_zero]
  simp_rw [scale]
  rw [integral_const_mul,← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add hb,sub_add_cancel]

theorem focus_window (h : HeatLaw P μ X) (hb : b ∈ Ioo (0:ℝ) 1) (hD : 0 < D)
    (k : ℝ) (ha : MeasurableSet A) :
    Integrable (fun ω => ∫ y in A, heatKernel D y
      ∂(focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)) P ∧
    (∫ ω, (∫ y in A, heatKernel D y ∂(focus b k 0 (X (1-b).toNNReal ω) : Measure ℝ)) ∂P) =
      b^(-k) * ∫ x, (∫ z in (fun z : ℝ => z / Real.sqrt b) ⁻¹' A,
        heatKernel (1-b) (z-x) * heatKernel (D*b) z) ∂(μ : Measure ℝ) := by
  let E := (fun z : ℝ => z / Real.sqrt b) ⁻¹' A
  have he : MeasurableSet E := ha.preimage (by fun_prop)
  have hp := mul_pos hD hb.1
  have ht := sub_pos.mpr hb.2
  obtain ⟨i,e⟩ := borel_mean h (Real.toNNReal_pos.mpr ht)
    ((continuous_heatKernel hp).measurable.indicator he)
    (indicator_nonneg fun _ _ => heatKernel_nonneg _ _)
    (B := heatKernel (D*b) 0) (fun z => by
      by_cases hz : z ∈ E
      · rw [indicator_of_mem hz]
        exact heatKernel_le_at_zero hp _
      rw [indicator_of_notMem hz]
      exact heatKernel_nonneg _ _)
  simp_rw [focus_read _ hb.1 hD k ha]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,e,Real.coe_toNNReal _ ht.le]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_indicator he]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ E <;> simp [hz]

end Unified.Local18
