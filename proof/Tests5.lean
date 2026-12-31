import Bound5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
structure Suite where
  S : ℝ → ℝ
  J : ℝ → ℝ
  W : ℝ → ℝ
  B : ℝ → ℝ
  F : ℝ → ℝ
  s : ContDiff ℝ ∞ S
  j : ContDiff ℝ ∞ J
  w : ContDiff ℝ ∞ W
  hB : ContDiff ℝ ∞ B
  hF : ContDiff ℝ ∞ F
  j0 : J 0 = 0
variable (A : Suite)
def psi (z : ℝ) (n : Measure ℝ) := z*P.sharp A.S z + z*P.sharp A.J z*C n + z*P.sharp A.W z*G n
def test (z : ℝ) (n : Measure ℝ) := P.psi A z n - P.H A.B z

theorem zero (n : Measure ℝ) : P.psi A 0 n = 0 ∧ P.test A 0 n = 0 ∧ P.H A.F 0 = 0 := by
  simp [test,psi,H]

theorem avg (n : Measure ℝ) [IsProbabilityMeasure n] {u : ℝ → ℝ} (h : ∀ t, ‖u t‖ ≤ 1) :
    |∫ t, u t ∂n| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (μ := n) (f := u) (Eventually.of_forall h))

theorem bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ∀ n : Measure ℝ, IsProbabilityMeasure n →
    |P.psi A t n| ≤ M ∧ |P.test A t n| ≤ M ∧ |P.H A.F t| ≤ M ∧ |P.H A.B t| ≤ M := by
  obtain ⟨a,ha,ha'⟩ := P.z_bdd (one A.s)
  obtain ⟨b,hb,hb'⟩ := P.z_bdd (one A.j)
  obtain ⟨c,hc,hc'⟩ := P.z_bdd (one A.w)
  obtain ⟨i,hi,hi'⟩ := P.H_bdd (one A.hB)
  obtain ⟨j,hj,hj'⟩ := P.H_bdd (one A.hF)
  refine ⟨a+b+c+i+j,by positivity,?_⟩
  intro t ht n hn
  have hC : |C n| ≤ 1 := avg n (fun t => by rw [Real.norm_eq_abs];exact avg n (K_bound t))
  have hG : |G n| ≤ 1 := by
    apply avg
    intro t
    rw [g, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have h : |P.psi A t n| ≤ a+b+c := by
    unfold psi
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (ha' t ht) ?_)) ?_)
    · rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hC).trans (hb' t ht)
    · rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hG).trans (hc' t ht)
  have h' : |P.test A t n| ≤ a+b+c+i := (abs_sub _ _).trans (add_le_add h (hi' t ht))
  exact ⟨by linarith,by linarith,by linarith [hj' t ht],by linarith [hi' t ht]⟩
#print axioms bounded

theorem polySmooth (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

def suiteOf (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0) : Suite :=
  ⟨(fun x => s.eval x),(fun x => j.eval x),(fun x => w.eval x),(fun x => b.eval x),
    (fun x => f.eval x), polySmooth _,polySmooth _,polySmooth _,polySmooth _,polySmooth _,hj⟩
#print axioms suiteOf
end Gen.Par
