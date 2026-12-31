import Unified.Theory08.WeakIntegratedPositiveWindow
import QZZoom
import Unified.Local18.ActualPositiveBands
import Unified.Local18.WeakHeightLowInput
import DF5Local
import FirstInputs

/-!
Only the quarter power at D₀ is required for the single-width interface.
The dynamics are the original weak equations with one and the same
white noise or marked Poisson measure. The kernel is fixed by that law.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem CriticalGeometry
open scoped Topology NNReal ENNReal
namespace Unified.Theory08

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {E : ℕ → ℝ → ℝ → Ω → ℝ}
    {α γ k ρ a b C ε K : ℝ} {n : ℕ}

open CriticalGeometry.DF5 CriticalGeometry.L40
open Unified.Local17.Physical (Law powerIndex white_actual_law jump_actual_law)
open SHEClosed.Actual.Regularity
open SHEClosed.Joint (scaling)
open Unified.Theory05 (ZoomWindow zoomCost_pos weak_zoom_weight_bound)
variable {H : Law}

def SharedZoomDriver (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (H : Law) (α γ : ℝ) (μ : FiniteMeasure ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) : Prop :=
  (∃ (W : WhiteNoise P F) (sx : Gaussian.WeakSolution W γ μ X u),
    Gaussian.WeakSolution W γ μ Y v ∧ α = 2 ∧ H = Shift.whiteKernel.{w} sx.admissible) ∨
  (∃ (δ : Stable.Index) (N : Stable.MarkedPRM δ P F) (sx : Stable.LocalWeakSolution N γ μ X u),
    Stable.LocalWeakSolution N γ μ Y v ∧ α = δ.val ∧
      H = Shift.jumpKernel.{w} (b := δ) sx.admissible)

/-- Pick a deterministic constant before the pair. Only one width is used. -/
theorem positive_window_price (hm : μ ≠ 0) (ha : 0 < a) (b : ℝ)
    (spec : OneWidth H (powerIndex α γ) ρ Φ) :
    ∃ C : ℝ, 0 < C ∧ ZoomWindow.{w} H α γ μ ρ (256*402) (a/400) b C := by
  obtain ⟨A,q⟩ := spec.cost
  have le : 0 ≤ max 0 A := le_max_left _ _
  have d : 0 < a/400 := by positivity
  refine ⟨_,zoomCost_pos μ (powerIndex α γ) ρ (256*402) d le,
    weak_zoom_weight_bound hm d (by norm_num) spec.positive le ?_ b⟩
  intro r hr hu ξ
  exact (q r hr hu ξ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 0 A) (Real.rpow_nonneg hr.le _))
    (add_nonneg (wideNonneg _ _) (wideNonneg _ _)))

theorem positive_window_of_comparison
    (hα : 1 < α) (hα' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (fx : firstMomentInput P F X u) (fy : firstMomentInput P F Y v)
    (lx : ∀ d : ℝ, 0 < d → lowInput P F X u α γ d (scaling α γ))
    (ly : ∀ d : ℝ, 0 < d → lowInput P F Y v α γ d (scaling α γ))
    (spec : OneWidth H (powerIndex α γ) ρ Φ)
    (sx : Marginal P F X (scaling α γ) ρ Φ) (sy : Marginal P F Y (scaling α γ) ρ Φ)
    (wx : weightInput P X (scaling α γ) ρ (256*402) (a/400) b C)
    (wy : weightInput P Y (scaling α γ) ρ (256*402) (a/400) b C)
    (ha : 0 < a) (ab : a < b) (hc : 0 < C)
    (cmp : comparisonInputs P F Φ X Y u v α γ ρ)
    (ei : errorInput P F X Y u v (scaling α γ) E) :
    PositiveWindow P F Φ X Y (scaling α γ) ρ a b C E := by
  obtain ⟨⟨d,hd,lin⟩,rig⟩ := cmp
  have bound := local_via_descent hα hα' hg hg' px py spec.meas spec.dom sx sy
    fx fy hd (lx d hd) (ly d hd) lin rig
  refine positive_window_of_sections px py mx my spec.meas spec.dom ?_ bound wx wy ha ab hc ei
  intro h hh _ s hs x
  rw [localDefect_eq]
  exact loss_nonneg px py spec.meas spec.dom sx sy hh hs x

/-- The single-width comparison interface. In particular no separate
local estimate, full family of weights or decay hypothesis is an input. -/
theorem weak_integrated_positive_error_one_width
    (hm : μ ≠ 0) (ha : 0 < a) (ab : a < b) (spec : OneWidth H (powerIndex α γ) ρ Φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : Type w} [ms : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
        {B : Filtration ℝ≥0 ms} [B.IsRightContinuous] [B.IsComplete Q]
        {A D : Paths.Process S} {f g : Paths.Field S},
      SharedZoomDriver Q B H α γ μ A D f g →
      comparisonInputs Q B Φ A D f g α γ ρ →
      ∀ E, errorInput Q B A D f g (scaling α γ) E →
        PositiveWindow Q B Φ A D (scaling α γ) ρ a b C E := by
  obtain ⟨C,hC,price⟩ := positive_window_price.{w} hm ha b spec
  refine ⟨C,hC,?_⟩
  intro S ms Q iq B rc cp A D f g pair cmp E ei
  rcases pair with ⟨W,hx,hy,rfl,rfl⟩ | ⟨δ,N,hx,hy,rfl,rfl⟩
  · have x := (gaussian_iff hm).mpr hx
    have y := (gaussian_iff hm).mpr hy
    obtain ⟨M,hM,bands⟩ := Local18.actual_pointwise_bands (white_actual_law.{w} hx.admissible)
    have band := fun ν hn => (bands ν hn 0).2
    exact positive_window_of_comparison (by norm_num : (1:ℝ) < 2) le_rfl
      hx.admissible.1 hx.admissible.2 x.paths y.paths
      (gaussianMassVariation hx).1 (gaussianMassVariation hy).1 (gaussianFirst hx) (gaussianFirst hy)
      (Local18.white_weak_height_low_input hx hm hM band)
      (Local18.white_weak_height_low_input hy hm hM band)
      spec (white_marginal x spec) (white_marginal y spec)
      (price S Q B A f (.inl ⟨W,hx,rfl,rfl⟩)) (price S Q B D g (.inl ⟨W,hy,rfl,rfl⟩))
      ha ab hC cmp ei
  · have x := (stable_iff hm).mpr hx
    have y := (stable_iff hm).mpr hy
    obtain ⟨M,hM,bands⟩ := Local18.actual_pointwise_bands (jump_actual_law.{w} (a:=δ) hx.admissible)
    have band := fun ν hn => (bands ν hn 0).2
    exact positive_window_of_comparison δ.property.1 δ.property.2.le
      hx.admissible.1 hx.admissible.2 x.paths y.paths
      (stableMassVariation hx).1 (stableMassVariation hy).1 (stableFirst hx) (stableFirst hy)
      (Local18.jump_weak_height_low_input hx hm hM band)
      (Local18.jump_weak_height_low_input hy hm hM band)
      spec (jump_marginal x spec) (jump_marginal y spec)
      (price S Q B A f (.inr ⟨δ,N,hx,rfl,rfl⟩)) (price S Q B D g (.inr ⟨δ,N,hy,rfl,rfl⟩))
      ha ab hC cmp ei

end Unified.Theory08
