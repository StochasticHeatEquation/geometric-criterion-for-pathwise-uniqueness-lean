import TimePair6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
theorem differentiate (hh : 0 < h) (hi : Integrable ρ) (x : ℝ) :
    P.Differentiation ρ x h := by
  have : IsFiniteMeasure (ac ρ) := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  exact ⟨P.time1 hh x,P.time2 hh x,P.time3 hh x,P.space1 hh,P.space2 hh x⟩
variable (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2)) (he : P.q1 ρ x h = z)
    (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0) (σ : ℝ)
include hh hz hr hp hi he
include hi2 in
theorem gaussian_full (ha : P.α = 2) :
    P.identityAt (suiteOf s j w b f hj) ρ x h z σ (P.physG (suiteOf s j w b f hj) h x ρ) :=
  P.edge_from_L2 hh hz hr hp hi hi2 he (P.differentiate hh hi x) s j w b f hj σ ha
theorem stable_reduction (α : Unified.Stable.Index) (ha : α.val = P.α)
    (hv : (∫ t, P.raw (suiteOf s j w b f hj) α z (P.law h x ρ) t ∂P.mu (P.dens h x z ρ)) =
      P.relativeNoise (suiteOf s j w b f hj) (P.allStats ρ x h z) P.Tzero z) :
    P.identityAt (suiteOf s j w b f hj) ρ x h z σ (P.physJ (suiteOf s j w b f hj) h x ρ α) :=
  P.stable_generator hh hz hr hp he (P.differentiate hh hi x) s j w b f hj σ α ha hv
#print axioms gaussian_full
#print axioms stable_reduction
end Gen.Par
