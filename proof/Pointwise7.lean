import Diag7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
def Ls (A : Suite) (ρ : ℝ → ℝ) (x h : ℝ) :=
  P.physical A (P.q1 ρ x h) (P.q2 ρ x h) (P.q3 ρ x h)
    (∫ y, deriv (deriv (P.weight h x)) y ∂ac ρ)
    (∫ y, deriv (deriv (fun s => P.weight h x s*g (P.coordT h x s))) y ∂ac ρ)
    (P.totalLap ρ x h) + P.physicalNoise A ρ x h

theorem pointwise_certified_generator
    (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0)
    (h x : ℝ) (hh : 0 < h) (ρ : ℝ → ℝ) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2))
    (hz : 0 < P.q1 ρ x h) (σ : ℝ) :
    let A := suiteOf s j w b f hj;
    let z := P.q1 ρ x h;
    (-h)*deriv (P.Psi A ρ x) h + σ*P.Psi A ρ x h + h*P.Ls A ρ x h -
      h/2*deriv (deriv (fun y => P.H A.F (P.q1 ρ y h))) x =
      z*P.Ω z*P.shape A (P.allStats ρ x h z) σ (P.v z) := by
  have : IsFiniteMeasure (ac ρ) := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  obtain ⟨e,g⟩ := P.singleLap (ρ := ρ) hh x
  intro A z
  rw [P.psi_scale A hh hi hz,P.psi_coord A hh hz,Ls,e,g,P.total_eq hh x hz]
  exact P.both hh hz hr hp hi hi2 rfl s j w b f hj σ

theorem pointwise_le (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0)
    (h x : ℝ) (hh : 0 < h) (ρ : ℝ → ℝ) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2))
    (hz : 0 < P.q1 ρ x h) (σ : ℝ)
    (hs : ∀ v ∈ Ioc (0:ℝ) 1, P.shape (suiteOf s j w b f hj)
      (P.allStats ρ x h (P.q1 ρ x h)) σ v ≤ 0) :
    let A := suiteOf s j w b f hj;
    (-h)*deriv (P.Psi A ρ x) h + σ*P.Psi A ρ x h + h*P.Ls A ρ x h -
      h/2*deriv (deriv (fun y => P.H A.F (P.q1 ρ y h))) x ≤ 0 := by
  exact (P.pointwise_certified_generator s j w b f hj h x hh ρ hr hp hi hi2 hz σ).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hz.le (P.om hz.le).1)
      (hs _ ⟨P.vp hz,(P.vr hz.le).2⟩))
#print axioms pointwise_certified_generator
#print axioms pointwise_le
end Gen.Par
