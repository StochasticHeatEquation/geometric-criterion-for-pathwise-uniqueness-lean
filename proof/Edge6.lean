import Kernels6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
theorem law_eq (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2)) (he : P.q1 ρ x h = z) :
    P.law h x ρ = ac (P.dens h x z ρ) := by
  have := P.law_prob hh hz he
  have : IsFiniteMeasure (ac (P.dens h x z ρ)) :=
    isFiniteMeasure_withDensity_ofReal (P.dens_int hh hz hr hp hi hi2 x).1.hasFiniteIntegral
  ext s hs
  have e := P.law_int hh hz hr hp he (b := s.indicator (fun _ => (1:ℝ)))
    (measurable_const.indicator hs)
  change (∫ t, s.indicator (fun _ => (1:ℝ)) t ∂P.law h x ρ) = _ at e
  rw [integral_indicator hs,integral_indicator hs,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e

theorem edge_from_L2 (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2)) (he : P.q1 ρ x h = z)
    (hd : P.Differentiation ρ x h)
    (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0) (σ : ℝ) (ha : P.α = 2) :
    P.identityAt (suiteOf s j w b f hj) ρ x h z σ (P.physG (suiteOf s j w b f hj) h x ρ) := by
  obtain ⟨h1,h2⟩ := P.dens_int hh hz hr hp hi hi2 x
  have := P.finite_mu (P.dens_m h x z hr) (P.dens_p hh hz hp x) h1 h2
  exact P.endpoint_generator hh hz hr hp he hd s j w b f hj σ ha
#print axioms edge_from_L2
#print axioms law_eq
end Gen.Par
