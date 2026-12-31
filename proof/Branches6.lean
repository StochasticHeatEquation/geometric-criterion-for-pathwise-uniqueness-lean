import Main6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
variable (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (he : P.q1 ρ x h = z) (hd : P.Differentiation ρ x h)
    (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0) (σ : ℝ)
include hh hz hr hp he hd
theorem endpoint_generator (ha : P.α = 2) [IsFiniteMeasure (P.mu (P.dens h x z ρ))] :
    P.identityAt (suiteOf s j w b f hj) ρ x h z σ (P.physG (suiteOf s j w b f hj) h x ρ) :=
  P.assemble hh hz he hd s j w b f hj σ _ (P.gaussian_scaled _ hh hz hr hp he ha)
theorem stable_generator (α : Unified.Stable.Index) (ha : α.val = P.α)
    (hv : (∫ t, P.raw (suiteOf s j w b f hj) α z (P.law h x ρ) t ∂P.mu (P.dens h x z ρ)) =
      P.relativeNoise (suiteOf s j w b f hj) (P.allStats ρ x h z) P.Tzero z) :
    P.identityAt (suiteOf s j w b f hj) ρ x h z σ (P.physJ (suiteOf s j w b f hj) h x ρ α) := by
  apply P.assemble hh hz he hd
  rw [P.stable_physical _ hh hz hp he α ha,
    P.mu_int (P.dens_m h x z hr) (P.dens_p hh hz hp x) (P.raw _ α z (P.law h x ρ)),hv]
#print axioms endpoint_generator
#print axioms stable_generator
end Gen.Par
