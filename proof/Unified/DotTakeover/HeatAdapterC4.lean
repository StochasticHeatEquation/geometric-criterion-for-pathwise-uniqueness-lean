import Unified.DotTakeover.HeatAdapterC3
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Gen.Par
open Unified.DotTakeover.ShapeGenerator
open Unified.Theory09 (weightedMass leftField preState regularHeat shapeDiagonal)
open Unified.Theory08
set_option maxHeartbeats 1800000
variable (P : Gen.Par)

/-- At zero heat mass the actual nonnegative finite state is zero; no
identification of the two zero-normalized probability laws is asserted. -/
theorem zero_density_adapter_C (h x : ℝ) (ρ : ℝ → ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hz : P.q1 ρ x h = 0) :
    ac ρ = 0 ∧ ρ =ᵐ[volume] 0 := by
  letI : IsFiniteMeasure (ac ρ) := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hsup : Function.support (P.weight h x) = univ :=
    Set.eq_univ_of_forall (fun y => (P.wp hh x y).ne')
  have hzero : ac ρ = 0 := by
    by_contra hn
    have hpos := (integral_pos_iff_support_of_nonneg
      (fun y => (P.wp hh x y).le) (P.weight_int hh (ac ρ) x)).mpr
      (by rw [hsup]; exact Measure.measure_univ_pos.mpr hn)
    exact (ne_of_gt hpos) hz
  have hi0 : (∫ y, ρ y) = 0 := by
    have e := ac_int hr hp (fun _ => (1:ℝ))
    rw [hzero] at e
    simpa using e.symm
  exact ⟨hzero,(integral_eq_zero_iff_of_nonneg hp hi).mp hi0⟩

theorem totalLap_sharpVariation_zero_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y) (hi : Integrable ρ)
    (hu : leftField u v = ρ) (hv : (preState X v : Measure ℝ) = ac ρ)
    (hz : P.q1 ρ x h = 0) :
    P.totalLap ρ x h / 2 = Unified.NGL.sharpVariation X u P.c h P.k x v := by
  obtain ⟨e,eρ⟩ := P.zero_density_adapter_C h x ρ hh hr hp hi hz
  have ed : (∫ y, 2*P.jump h x y*ρ y^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [eρ] with y hy
    simp [hy]
  have ew := P.heat_q1_adapter_C h x ρ u v hh hr hp hu
  unfold Unified.NGL.sharpVariation
  dsimp only
  rw [P.regularHeat_integral_C h x hh X v, hv,e,shapeDiagonal,← ew,hz,totalLap,e,ed]
  simp

/-- Both zero and positive states use the literal, same-sharp heat variation.
The positivity case is the only one consumed by the active certificate drift. -/
theorem totalLap_sharpVariation_all_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y) (hi : Integrable ρ)
    (hu : leftField u v = ρ) (hv : (preState X v : Measure ℝ) = ac ρ) :
    P.totalLap ρ x h / 2 = Unified.NGL.sharpVariation X u P.c h P.k x v := by
  have hq : 0 ≤ P.q1 ρ x h := integral_nonneg (fun y => (P.wp hh x y).le)
  rcases eq_or_lt_of_le hq with e|e
  · exact P.totalLap_sharpVariation_zero_C h x ρ X u v hh hr hp hi hu hv e.symm
  · exact P.totalLap_sharpVariation_C h x ρ X u v hh hr hp hu hv e

/-- The sharp factors can differ at zero under their two conventions.
On a positive heat-mass state both the values and local derivatives agree. -/
theorem densityHeat_congr_positive_C (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : leftField u v = ρ) (hv : (preState X v : Measure ℝ) = ac ρ)
    (hz : 0 < P.q1 ρ x h) (B B' : ℝ → ℝ) (eqB : ∀ z, 0 < z → B z = B' z) (i : Fin 4) :
    Unified.NGL.densityHeat X u B i P.c h P.k x v =
      Unified.NGL.densityHeat X u B' i P.c h P.k x v := by
  have hD : deriv B (P.q1 ρ x h) = deriv B' (P.q1 ρ x h) := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hz] with z h
    exact eqB z h
  simp_rw [P.densityHeat_coordinates_C h x ρ X u v hh hr hp hu hv hz]
  fin_cases i <;> simp [heatChain,eqB _ hz,hD]

#print axioms zero_density_adapter_C
#print axioms totalLap_sharpVariation_zero_C
#print axioms totalLap_sharpVariation_all_C
#print axioms densityHeat_congr_positive_C
end Gen.Par
