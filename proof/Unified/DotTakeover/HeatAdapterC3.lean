import Unified.DotTakeover.HeatAdapterC2
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Gen.Par
open Unified.Theory08
open Unified.DotTakeover.ShapeGenerator
open Unified.Theory09 (weightedMass leftField preState regularHeat shapeDiagonal)
set_option maxHeartbeats 2500000
variable (P : Gen.Par)

theorem totalLap_sharpVariation_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : leftField u v = ρ) (hv : (preState X v : Measure ℝ) = ac ρ)
    (hz : 0 < P.q1 ρ x h) :
    P.totalLap ρ x h / 2 = Unified.NGL.sharpVariation X u P.c h P.k x v := by
  have e : P.classical h x = P.smoothLap h x := by
    funext p
    rw [classical]
    split
    · rfl
    · exact P.lap_off hh x ‹_›
  unfold Unified.NGL.sharpVariation
  dsimp only
  rw [P.regularHeat_integral_C h x hh X v, hv,
    ← P.heat_cusp_diagonal_adapter_C h x ρ u v hh hr hp hu hz, totalLap,e]
  ring

theorem heat_q2_adapter_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : leftField u v = ρ) :
    P.q2 ρ x h = leftL u (Unified.Theory09.weight h P.k x) P.c h x v := by
  unfold q2 leftL leftWeighted
  rw [ac_int hr hp, hu, P.heat_weight_adapter_C h x hh]
  apply integral_congr_ae
  filter_upwards with y
  change ρ y * (Unified.Theory09.weight h P.k x y * originalG (shapeCoordinate P.c h x y)) = _
  ring

theorem heat_q3_adapter_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : leftField u v = ρ) :
    P.q3 ρ x h = leftQ u (Unified.Theory09.weight h P.k x) P.c h x v := by
  unfold q3 two leftQ leftWeighted
  rw [ac_int hr hp, hu,P.heat_weight_adapter_C h x hh]
  apply integral_congr_ae
  filter_upwards with y
  have e : (∫ w, Unified.Theory09.weight h P.k x w *
      Unified.Theory08.K (P.coordT h x y) (P.coordT h x w) ∂ac ρ) =
      ∫ w, Unified.Theory09.weight h P.k x w * ρ w *
        originalK (shapeCoordinate P.c h x y) (shapeCoordinate P.c h x w) := by
    rw [ac_int hr hp]
    apply integral_congr_ae
    filter_upwards with w
    change ρ w * (Unified.Theory09.weight h P.k x w *
      originalK (shapeCoordinate P.c h x y) (shapeCoordinate P.c h x w)) = _
    ring
  rw [e]
  ring

theorem weightedMass_adapter_C (ρ : ℝ → ℝ) {Ω : Type*} (u : Unified.Paths.Field Ω)
    (v : Ω × ℝ) (f : ℝ → ℝ) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : leftField u v = ρ) :
    weightedMass u f v = ∫ y, f y ∂ac ρ := by
  unfold weightedMass
  rw [hu, ac_int hr hp]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem densityHeat_coordinates_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : leftField u v = ρ) (hv : (preState X v : Measure ℝ) = ac ρ)
    (hz : 0 < P.q1 ρ x h) (B : ℝ → ℝ) (i : Fin 4) :
    Unified.NGL.densityHeat X u B i P.c h P.k x v =
      heatChain B (deriv B) (P.q1 ρ x h) (P.q2 ρ x h) (P.q3 ρ x h)
        ((1/2:ℝ) * ∫ y, deriv (deriv (P.weight h x)) y ∂ac ρ)
        ((1/2:ℝ) * ∫ y, deriv (deriv (fun y => P.weight h x y * Unified.Theory08.g (P.coordT h x y))) y ∂ac ρ)
        (P.totalLap ρ x h / 2) i := by
  unfold Unified.NGL.densityHeat
  dsimp only
  rw [← P.heat_q1_adapter_C h x ρ u v hh hr hp hu,
    ← P.heat_q2_adapter_C h x ρ u v hh hr hp hu,
    ← P.heat_q3_adapter_C h x ρ u v hh hr hp hu,
    weightedMass_adapter_C ρ u v _ hr hp hu,
    weightedMass_adapter_C ρ u v _ hr hp hu,
    ← P.heat_weight_adapter_C h x hh,
    ← P.heat_profile_adapter_C h x hh,
    ← P.totalLap_sharpVariation_C h x ρ X u v hh hr hp hu hv hz]

theorem physical_heatChain_C (A : Suite) {z : ℝ} (hz : 0 < z) (L Q l₁ l₂ l₃ : ℝ) :
    P.physical A z L Q l₁ l₂ l₃ =
      heatChain (P.sharp A.S) (deriv (P.sharp A.S)) z L Q (l₁/2) (l₂/2) (l₃/2) 0 +
      heatChain (P.sharp A.J) (deriv (P.sharp A.J)) z L Q (l₁/2) (l₂/2) (l₃/2) 2 +
      heatChain (P.sharp A.W) (deriv (P.sharp A.W)) z L Q (l₁/2) (l₂/2) (l₃/2) 1 -
      heatChain (P.sharp A.B) (deriv (P.sharp A.B)) z L Q (l₁/2) (l₂/2) (l₃/2) 3 := by
  obtain ⟨a,b,c⟩ := P.partials A hz L Q
  unfold physical
  rw [a,b,c]
  simp [heatChain,gradient,(P.sharp_diff A.s hz).deriv,(P.sharp_diff A.j hz).deriv,
    (P.sharp_diff A.w hz).deriv]
  field_simp
  ring

theorem physical_densityHeat_C (A : Suite) (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : leftField u v = ρ) (hv : (preState X v : Measure ℝ) = ac ρ)
    (hz : 0 < P.q1 ρ x h) :
    P.physical A (P.q1 ρ x h) (P.q2 ρ x h) (P.q3 ρ x h)
      (∫ y, deriv (deriv (P.weight h x)) y ∂ac ρ)
      (∫ y, deriv (deriv (fun y => P.weight h x y * Unified.Theory08.g (P.coordT h x y))) y ∂ac ρ)
      (P.totalLap ρ x h) =
    Unified.NGL.densityHeat X u (P.sharp A.S) 0 P.c h P.k x v +
    Unified.NGL.densityHeat X u (P.sharp A.J) 2 P.c h P.k x v +
    Unified.NGL.densityHeat X u (P.sharp A.W) 1 P.c h P.k x v -
    Unified.NGL.densityHeat X u (P.sharp A.B) 3 P.c h P.k x v := by
  simp_rw [P.densityHeat_coordinates_C h x ρ X u v hh hr hp hu hv hz]
  rw [P.physical_heatChain_C A hz]
  simp only [div_eq_mul_inv]
  ring

#print axioms totalLap_sharpVariation_C
#print axioms heat_q2_adapter_C
#print axioms heat_q3_adapter_C
#print axioms weightedMass_adapter_C
#print axioms densityHeat_coordinates_C
#print axioms physical_heatChain_C
#print axioms physical_densityHeat_C
end Gen.Par
