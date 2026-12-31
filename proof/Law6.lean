import Raw6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
def ac (ρ : ℝ → ℝ) := volume.withDensity (fun y => ENNReal.ofReal (ρ y))
def invT (h x t : ℝ) := t/√(P.c/h)+x
def dens (h x z : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :=
  P.weight h x (P.invT h x t) * ρ (P.invT h x t) / z / √(P.c/h)
theorem aw (h x : ℝ) : Measurable (P.weight h x) := by unfold weight;fun_prop
theorem tw (h x : ℝ) : Measurable (P.coordT h x) := by unfold coordT;fun_prop
theorem wp {h : ℝ} (hh : 0 < h) (x y : ℝ) : 0 < P.weight h x y := by
  unfold weight φ;positivity
theorem dens_eq {h : ℝ} (hh : 0 < h) (x z : ℝ) (ρ : ℝ → ℝ) (y : ℝ) :
    P.weight h x y * ρ y / z = P.dens h x z ρ (P.coordT h x y) * √(P.c/h) := by
  have hc := P.cp
  have e : P.invT h x (P.coordT h x y) = y := by
    rw [invT,coordT,mul_div_cancel_left₀ _ (by positivity)];ring
  rw [dens,e,div_mul_cancel₀ _ (by positivity)]
theorem ac_int {ρ : ℝ → ℝ} (hr : Measurable ρ) (hp : ∀ x, 0 ≤ ρ x) (b : ℝ → ℝ) :
    (∫ x, b x ∂ac ρ) = ∫ x, ρ x*b x := by
  rw [ac,integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal,hp]
theorem moment {a T : ℝ → ℝ} {m : Measure ℝ} (ha : Measurable a) (ht : Measurable T)
    (hp : ∀ y, 0 ≤ a y) (hz : 0 < z) (he : (∫ y, a y ∂m) = z) (hb : Measurable b) :
    (∫ y, a y*b (T y) ∂m) = z*(∫ t, b t ∂normalized a T m) := by
  rw [normalized,he,integral_smul_measure,integral_map ht.aemeasurable hb.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (show 0 ≤ 1/z by positivity), ENNReal.toReal_ofReal (hp _)]
  field_simp
#print axioms moment
end Gen.Par
