import Average7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
def physicalNoise (A : Suite) (ρ : ℝ → ℝ) (x h : ℝ) :=
  if ha : P.α < 2 then P.physJ A h x ρ ⟨P.α,P.a1,ha⟩ else P.physG A h x ρ

theorem both (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2)) (he : P.q1 ρ x h = z)
    (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0) (σ : ℝ) :
    P.identityAt (suiteOf s j w b f hj) ρ x h z σ (P.physicalNoise (suiteOf s j w b f hj) ρ x h) := by
  unfold physicalNoise
  split
  next ha =>
    let α : Unified.Stable.Index := ⟨P.α,P.a1,ha⟩
    have := P.law_prob hh hz he
    obtain ⟨h1,h2⟩ := P.dens_int hh hz hr hp hi hi2 x
    have := P.finite_mu (P.dens_m h x z hr) (P.dens_p hh hz hp x) h1 h2
    exact P.stable_reduction hh hz hr hp hi he s j w b f hj σ α rfl
      (P.integrated7 α s j w b f hj rfl hz _ _ _)
  next ha => exact P.gaussian_full hh hz hr hp hi hi2 he s j w b f hj σ (le_antisymm P.a2 (le_of_not_gt ha))

def Psi (A : Suite) (ρ : ℝ → ℝ) (x h : ℝ) := P.psi A (P.q1 ρ x h) (P.law h x ρ)
theorem psi_coord (A : Suite) (hh : 0 < h) (hz : 0 < P.q1 ρ x h) :
    P.Psi A ρ x h = P.coord A (P.q1 ρ x h) (P.q2 ρ x h) (P.q3 ρ x h) := by
  obtain ⟨hu,hw,_⟩ := P.q_coords hh hz rfl
  rw [hu,hw,P.coord_eq A hz];rfl

theorem psi_scale (A : Suite) (hh : 0 < h) (hi : Integrable ρ) (hz : 0 < P.q1 ρ x h) :
    deriv (P.Psi A ρ x) h =
    deriv (fun t => P.coord A (P.q1 ρ x t) (P.q2 ρ x t) (P.q3 ρ x t)) h := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioi_mem_nhds hh,(P.differentiate hh hi x).heat1.continuousAt.eventually
    (Ioi_mem_nhds hz)] with r hr hq
  exact P.psi_coord A hr hq
#print axioms both
#print axioms psi_scale
end Gen.Par
