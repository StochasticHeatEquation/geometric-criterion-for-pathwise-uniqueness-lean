import L16R5.DF5R3Slab
import DF5Restart
import Unified.Local17.ZoomRescaled

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open SHEUnified.Group11.Fibre.DF5
open Unified.Local17
set_option maxHeartbeats 1800000
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {j : Driver}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {k h γ ρ : ℝ} {x : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

abbrev τ₄ (h : ℝ) := (402*h).toNNReal

theorem τ₄_coe (hh : 0 < h) : (τ₄ h : ℝ) = 402*h :=
  Real.coe_toNNReal _ (by positivity)

theorem τ₄_pos (hh : 0 < h) : 0 < τ₄ h := Real.toNNReal_pos.mpr (by positivity)

theorem scale_both (c : Coupled j P F γ μ ν X Y u v)
    (hh : 0 < h) (x : ℝ) :
    let k := SHEClosed.Joint.scaling j.order γ
    let T := τ₄ h
    Coupled j P (Zoom.changed F (τ₄_pos hh)) γ
      (zoomState μ (402*h) k x) (zoomState ν (402*h) k x)
      (Zoom.process T k x X) (Zoom.process T k x Y)
      (Zoom.field T k x u) (Zoom.field T k x v) := by
  have ex (ξ : FiniteMeasure ℝ) (d : ℝ) :
      zoomState ξ (402*h) d x = Physical.focus (τ₄ h) d x ξ := by
    rw [τ₄_coe hh]
    rfl
  dsimp only
  rw [ex,ex]
  cases j with
  | white =>
    obtain ⟨W,hx,hy⟩ := c
    exact ⟨Zoom.noise W (τ₄_pos hh) x,Zoom.white_solution (τ₄_pos hh) x hx,
      Zoom.white_solution (τ₄_pos hh) x hy⟩
  | jump a =>
    obtain ⟨D,hx,hy⟩ := c
    exact ⟨Zoom.Jump.scaledPRM D (τ₄_pos hh) x,Zoom.Jump.solution (τ₄_pos hh) x hx,
      Zoom.Jump.solution (τ₄_pos hh) x hy⟩

theorem scale_twice (hh : 0 < h) (k x : ℝ) (ξ : FiniteMeasure ℝ) :
    focus 402 k 0 (zoomState ξ h k x) = zoomState ξ (402*h) k x := by
  rw [mul_comm (402:ℝ) h]
  exact Zoom.focus_center (by norm_num : (0:ℝ)<402) hh k x ξ

omit m in
theorem scale_future (hh : 0 < h) (k x : ℝ) (X : Paths.Process Ω) (ω : Ω) :
    atZoom Φ (Zoom.process (τ₄ h) k x X) k (1-401/402) 1 0 ω =
      Φ (zoomState (X (401*h).toNNReal ω) h k x) := by
  have le : h ≤ (τ₄ h : ℝ) := by rw [τ₄_coe hh]; linarith
  have eq := Zoom.second_zoom (τ₄_pos hh) k x X ω hh le
  have a : h/(τ₄ h : ℝ) = 1-401/402 := by rw [τ₄_coe hh]; field_simp; ring
  have b : (τ₄ h : ℝ)-h = 401*h := by rw [τ₄_coe hh]; ring
  rw [a,b] at eq
  exact congrArg Φ eq

omit [IsProbabilityMeasure P] in
theorem scale_loss (hh : 0 < h) (k ρ x : ℝ) :
    unitDefect P (Zoom.process (τ₄ h) k x X) (Zoom.process (τ₄ h) k x Y)
      (zoomState μ (402*h) k x) (zoomState ν (402*h) k x) k ρ Φ =
    expected μ ν Φ k ρ h x (∫ z, future X Y Φ k h x z ∂P) := by
  have a : (1-401/402:ℝ)^(-ρ) = (402:ℝ)^ρ := by
    rw [show (1-401/402:ℝ) = (402:ℝ)⁻¹ by norm_num,Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num),inv_inv]
  unfold unitDefect expected
  dsimp only
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [a,scale_future hh,scale_future hh]
  set c := (402:ℝ)^ρ
  have hc : 0 ≤ c := by unfold c; positivity
  unfold future affinityRead
  rw [show ∀ z y : ℝ, c*z*(c*y) = (c*c)*(z*y) by intros; ring,
    Real.sqrt_mul (mul_nonneg hc hc),Real.sqrt_mul_self hc]

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.τ₄_coe
#print axioms CriticalGeometry.DF5.τ₄_coe
#check @CriticalGeometry.DF5.τ₄_pos
#print axioms CriticalGeometry.DF5.τ₄_pos
#check @CriticalGeometry.DF5.scale_both
#print axioms CriticalGeometry.DF5.scale_both
#check @CriticalGeometry.DF5.scale_twice
#print axioms CriticalGeometry.DF5.scale_twice
#check @CriticalGeometry.DF5.scale_future
#print axioms CriticalGeometry.DF5.scale_future
#check @CriticalGeometry.DF5.scale_loss
#print axioms CriticalGeometry.DF5.scale_loss
