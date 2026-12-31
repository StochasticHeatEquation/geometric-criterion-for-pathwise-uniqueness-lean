import Moments18

open MeasureTheory Set Filter
open Unified.Theory06 Unified.Theory07 SHEUnified.Group24
open Gen Gen.Par CertSign
open L29Shape (Quotients functional sigma body)
noncomputable section
namespace L18Finite
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

variable (P : Gen.Par) (A : Suite) (M : Stats) (q : Fin 8 → ℝ → ℝ)

def shiftRate (P : Gen.Par) := sigma P.x₀ P.k

/-- Continuous quotient convention at v = 0, shared by the complete shape test. -/
def extended (σ v : ℝ) :=
  let Nq := fun (i : ℕ) (k : Fin 8) => (17/25:ℝ)*P.d^i*q k v
  P.drift A M σ v + P.noise M (Nq 1 0) (Nq 2 1) (Nq 1 2) (Nq 0 3)
    (Nq 1 4) (Nq 2 5) (Nq 1 6) (Nq 2 7)

theorem quotient_pos {v : ℝ} (hv : 0 < v) {z a : ℝ}
    (he : v*a = (1-v)*z) : (17/25)*(1-v)*z/v = (17/25)*a := by
  rw [div_eq_iff hv.ne']
  linear_combination -(17/25)*he

theorem extended_pos (σ : ℝ) {v : ℝ} (hv : 0 < v)
    (hq : Quotients A.S A.B A.J A.W q) :
    extended P A M q σ v = P.shape A M σ v := by
  have E (i : Fin 8) := quotient_pos hv ((hq i).2 v)
  have e0 : N (D A.S) v = 17/25*q 0 v := E 0
  have e1 : N (D (D A.S)) v = 17/25*q 1 v := E 1
  have e2 : N (D A.B) v = 17/25*q 2 v := E 2
  have e3 : N A.J v = 17/25*q 3 v := E 3
  have e4 : N (D A.J) v = 17/25*q 4 v := E 4
  have e5 : N (D (D A.J)) v = 17/25*q 5 v := E 5
  have e6 : N (D A.W) v = 17/25*q 6 v := E 6
  have e7 : N (D (D A.W)) v = 17/25*q 7 v := E 7
  rw [shape,noiseN,e0,e1,e2,e3,e4,e5,e6,e7]
  unfold extended
  dsimp only
  congr 2 <;> ring

theorem body_eq (v : ℝ) :
    body P.d P.c P.k (P.k+shiftRate P) P.p P.α M.m M.r M.u M.D M.C M.U M.V M.G M.T M.H
      (P.RB A.S v) (P.RB (A.B+A.F) v) (P.RB A.J v) (P.RB A.W v)
      (P.RB (D A.S) v) (P.RB (D A.F) v) (P.RB (D A.J) v) (P.RB (D A.W) v)
      (fun t => q t v) = extended P A M q (shiftRate P) v := by
  unfold body extended drift action BC BG noise
  dsimp only
  ring

theorem functional_eq {n : ℝ → ℝ} (hm : Measurable n) (hp : ∀ x, 0 ≤ n x)
    (v : ℝ) :
    functional P.α P.j n A.S A.B A.F A.J A.W q v =
      extended P A (stats (ac n) (P.mu n) n) q (shiftRate P) v := by
  rw [real_stats P hm hp,← body_eq]
  unfold functional
  dsimp only
  rw [← P.ke]
  have he : L29Shape.transform (2*P.k+1)⁻¹ (P.j-1) = P.RB :=
    funext (transform_eq P)
  rw [he]
  rfl

#print axioms quotient_pos
#print axioms extended_pos
#print axioms body_eq
#print axioms functional_eq
end L18Finite
