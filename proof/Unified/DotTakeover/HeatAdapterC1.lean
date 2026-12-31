import Pointwise7
import Unified.DotTakeover.NGL.Density
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Gen.Par
open Unified.Theory08
open Unified.DotTakeover.ShapeGenerator
set_option maxHeartbeats 1500000
variable (P : Gen.Par)

theorem heat_weight_adapter_C (h x : ℝ) (hh : 0 < h) :
    P.weight h x = Unified.Theory09.weight h P.k x := by
  funext y
  unfold Gen.Par.weight Unified.Theory09.weight SheTheorem.heatKernel
  rw [ite_eq_left hh, show -(P.k+1/2) = -P.k + -(1/2:ℝ) by ring,
    Real.rpow_add hh, Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
    mul_inv, Real.rpow_neg hh.le, Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
  unfold Gen.Par.φ
  ring

theorem heat_coordinate_adapter_C (c : ℝ) (hc : c = P.c) (h x : ℝ) :
    P.coordT h x = shapeCoordinate c h x := by
  subst c
  rfl

theorem heat_profile_adapter_C (h x : ℝ) (hh : 0 < h) :
    (fun y => P.weight h x y * Unified.Theory08.g (P.coordT h x y)) =
      Unified.NG.profile P.c h P.k x := by
  rw [P.heat_weight_adapter_C h x hh]
  rfl

theorem heat_dens_adapter_C (h x z : ℝ) (ρ : ℝ → ℝ) (hh : 0 < h) :
    P.dens h x z ρ =
      Unified.Theory09.normalized (√(P.c/h)) x z (Unified.Theory09.weight h P.k x) ρ := by
  have hw := P.heat_weight_adapter_C h x hh
  funext t
  unfold Gen.Par.dens Gen.Par.invT Unified.Theory09.normalized
  rw [hw, show t / √(P.c/h) + x = x + (√(P.c/h))⁻¹*t by rw [div_eq_mul_inv]; ring]
  ring

theorem heat_q1_adapter_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : Unified.Theory09.leftField u v = ρ) :
    P.q1 ρ x h = Unified.Theory09.weightedMass u (Unified.Theory09.weight h P.k x) v := by
  unfold Gen.Par.q1 Unified.Theory09.weightedMass
  rw [ac_int hr hp, P.heat_weight_adapter_C h x hh, hu]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem heat_shape_diagonal_adapter_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : Unified.Theory09.leftField u v = ρ) :
    Unified.Theory09.shapeDiagonal u (√(P.c/h)) x (Unified.Theory09.weight h P.k x) v =
      (P.q1 ρ x h)^2 * ∫ t, P.dens h x (P.q1 ρ x h) ρ t ^ 2 := by
  unfold Unified.Theory09.shapeDiagonal
  dsimp only
  rw [← P.heat_q1_adapter_C h x ρ u v hh hr hp hu, hu,
      P.heat_dens_adapter_C h x _ ρ hh]

theorem heat_cusp_diagonal_adapter_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : Unified.Theory09.leftField u v = ρ) (hz : 0 < P.q1 ρ x h) :
    (∫ y, 2*P.jump h x y*ρ y^2)/2 =
      (-2*(119/100:ℝ)*(P.c/h)) *
      Unified.Theory09.shapeDiagonal u (√(P.c/h)) x (Unified.Theory09.weight h P.k x) v := by
  rw [P.diagonal hh x hz, P.heat_shape_diagonal_adapter_C h x ρ u v hh hr hp hu]
  ring

#print axioms heat_weight_adapter_C
#print axioms heat_profile_adapter_C
#print axioms heat_dens_adapter_C
#print axioms heat_q1_adapter_C
#print axioms heat_shape_diagonal_adapter_C
#print axioms heat_cusp_diagonal_adapter_C
end Gen.Par
