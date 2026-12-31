import Heat6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
def identityAt (A : Suite) (ρ : ℝ → ℝ) (x h z σ J : ℝ) : Prop :=
  -h*deriv (fun t => P.coord A (P.q1 ρ x t) (P.q2 ρ x t) (P.q3 ρ x t)) h +
    σ*P.coord A z (P.q2 ρ x h) (P.q3 ρ x h) +
    h*(P.physical A z (P.q2 ρ x h) (P.q3 ρ x h)
      (P.lap1 ρ x h) (P.lap2 ρ x h) (P.lap3 ρ x h) + J) -
    h/2*deriv (deriv (fun y => P.H A.F (P.q1 ρ y h))) x =
      z*P.Ω z*P.shape A (P.allStats ρ x h z) σ (P.v z)

theorem assemble (hh : 0 < h) (hz : 0 < z) (he : P.q1 ρ x h = z)
    (hd : P.Differentiation ρ x h)
    (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0) (σ J : ℝ)
    (hn : h*J = P.scale z * P.relativeNoise (suiteOf s j w b f hj)
      (P.allStats ρ x h z) P.Tzero z) :
    P.identityAt (suiteOf s j w b f hj) ρ x h z σ J := by
  let M := P.allStats ρ x h z
  obtain ⟨hu,hw,hu'⟩ := P.q_coords hh hz he
  obtain ⟨hm,ht,hg,hdg⟩ := P.heat_moments hh hz he
  change P.q2 ρ x h = z*M.G at hu
  change P.q3 ρ x h = z^2*M.C at hw
  change P.two ρ x h width = z^2*M.U at hu'
  have hc := P.cp
  refine P.generator (suiteOf s j w b f hj) M (r := P.q1 ρ x) (u := P.q2 ρ x) (w := P.q3 ρ x)
    (X := fun y => P.q1 ρ y h) (x := x) (l1 := P.lap1 ρ x h) (l2 := P.lap2 ρ x h)
    (l3 := P.lap3 ρ x h) hh hz he hu hw hd.heat1.differentiableAt hd.heat2.differentiableAt
    hd.heat3.differentiableAt he (Eventually.of_forall (fun y => (hd.space y).differentiableAt))
    hd.space2.differentiableAt ?_ ?_ ?_ ?_ hd.space2.deriv ?_ P.Tzero
    (P.inversion s) (P.inversion b) (P.inversion j) (P.inversion w) hn
  · rw [hd.heat1.deriv,lap1,he];field_simp <;> ring
  · rw [hd.heat2.deriv,lap2,hu,ht,BG];unfold M;field_simp <;> ring
  · rw [hd.heat3.deriv,lap3,hw,hu',hdg,BC];unfold M;field_simp <;> ring
  · rw [lap1,hm,he];unfold M;field_simp <;> ring
  · rw [(hd.space x).deriv,div_pow,Real.sq_sqrt (by positivity),hg];unfold M;field_simp
#print axioms assemble
end Gen.Par
