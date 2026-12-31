import Diag6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite) {h x : ℝ} {ρ : ℝ → ℝ}
def law (h x : ℝ) (ρ : ℝ → ℝ) := normalized (P.weight h x) (P.coordT h x) (ac ρ)
def physJ (h x : ℝ) (ρ : ℝ → ℝ) (α : Unified.Stable.Index) :=
  ∫ y, ρ y^P.j * levy α (inserted (P.test A) (P.weight h x) (P.coordT h x) (ac ρ) y)
def physG (h x : ℝ) (ρ : ℝ → ℝ) :=
  ∫ y, ρ y^P.j * rightD (rightD (inserted (P.test A) (P.weight h x) (P.coordT h x) (ac ρ) y)) 0
theorem law_prob (hh : 0 < h) (hz : 0 < z) (he : (∫ y, P.weight h x y ∂ac ρ) = z) :
    IsProbabilityMeasure (P.law h x ρ) :=
  normalized_probability (fun y => (P.wp hh x y).le) (P.tw h x) (he.symm ▸ hz)
theorem stable_physical (hh : 0 < h) (hz : 0 < z) (hp : ∀ y, 0 ≤ ρ y)
    (he : (∫ y, P.weight h x y ∂ac ρ) = z) (α : Unified.Stable.Index) (ha : α.val = P.α) :
    h * P.physJ A h x ρ α = P.scale z *
      ∫ t, P.dens h x z ρ t * P.ζ (P.dens h x z ρ) t * P.raw A α z (P.law h x ρ) t := by
  have := P.law_prob hh hz he
  apply P.scaled hh hz _ _ _ _ (P.dens_p hh hz hp x) hp (P.dens_eq hh x z ρ)
  intro y
  have e := (P.marks A (fun u => (P.wp hh x u).le) (P.tw h x)
    (he.symm ▸ hz : 0 < ∫ u, P.weight h x u ∂ac ρ) (P.wp hh x y)).1 α
  rw [he,ha] at e
  rw [← P.raw_actual A α hz]
  exact e
theorem gauss_physical (hh : 0 < h) (hz : 0 < z) (hp : ∀ y, 0 ≤ ρ y)
    (he : (∫ y, P.weight h x y ∂ac ρ) = z) (ha : P.α = 2) :
    h * P.physG A h x ρ = P.scale z *
      ∫ t, P.dens h x z ρ t * P.ζ (P.dens h x z ρ) t *
        rightD (rightD (relative (P.test A) z (P.law h x ρ) t)) 0 := by
  apply P.scaled hh hz _ _ _ _ (P.dens_p hh hz hp x) hp (P.dens_eq hh x z ρ)
  intro y
  have e := (P.marks A (fun u => (P.wp hh x u).le) (P.tw h x)
    (he.symm ▸ hz : 0 < ∫ u, P.weight h x u ∂ac ρ) (P.wp hh x y)).2
  rw [he] at e
  rw [ha,rpow_two,show z*(P.weight h x y/z)^2=P.weight h x y^2/z by field_simp]
  exact e
#print axioms stable_physical
#print axioms gauss_physical
end Gen.Par
