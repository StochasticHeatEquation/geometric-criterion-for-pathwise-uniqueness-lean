import Unified.Theory02.Support
import Unified.Theory07.Perturb
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Unified.Theory02 Unified.Theory07 MeasureTheory Real
namespace CertSupport
set_option maxHeartbeats 1500000

abbrev rate : ℝ := 119/100

/-- Original zero-based columns, with w,u,U kept explicit. -/
def Y (n : ℝ → ℝ) (β w u U : ℝ) : Row :=
  let z := zeta phiZero β n
  let r := avg n z
  let C := interaction rate n n
  let G := avg n gauss
  ![1, r, r^2, w, u, diag n, C, r*C, coupling rate n z, G, r*G,
    avg n (fun t => t^2*gauss t), avg n (fun t => z t*gauss t), second n z, U,
    avg n (fun t => z t^2 / gauss t), avg n (fun t => gauss t*(1-gauss t)), G^2, C^2]

def perturbRow (q p b y u₀ a : ℝ) : Row :=
  let η := 1-y
  let τ := y/u₀
  let s := (2/rate)/(1+b^2)
  let M := (b^2/(1+b^2))/(1+(π-arctan b)/b)
  ![-M*(1+τ^2*u₀^2/(2*η))-s*phiZero*a*linOffset p y u₀,
    M*(2*τ+τ^2*2*u₀/(2*η))+s*phiZero*a*linSlope p y,
    -M*τ^2,0,0,-s,2*η-η^2,0,-2*η*τ,-s*phiZero*Lzero a q p,0,0,0,
    -M*τ^2/(2*η),0,0,0,0,0]

theorem perturb_row {n : ℝ → ℝ} {q β p b y u₀ a : ℝ}
    (hb : 0 < b) (hn : Density n) (hq : 0 ≤ q) (hqb : q ≤ β) (hbp : β ≤ p)
    (hp : p ≤ 1/2) (hy : 0 < y) (hy' : y < 1) (hu : 0 < u₀)
    (ha : 0 < a) (hs : linSlope p y ≤ 1) (w u U : ℝ) :
    evalRow (perturbRow q p b y u₀ a) (Y n β w u U) ≤ 0 := by
  have h := cert_support_test hb hn hq hqb hbp hp hy hy' hu ha hs
  simp only [evalRow,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,perturbRow,Y,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_zero,zero_mul,zero_add,add_zero]
  unfold rate
  dsimp only at h
  exact le_trans (le_of_eq (by ring)) h

theorem parabolic_row {a C N t : ℝ} (ht : 0 ≤ t) (hn : 0 < N)
    (h : (max 0 a)^2 ≤ C*N) : (2*t*a-t^2)/N-C ≤ 0 := by
  apply sub_nonpos.mpr
  rw [div_le_iff₀ hn]
  nlinarith only [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) a) ht,
    sq_nonneg (max 0 a-t),h]

theorem variance_row {D z w : ℝ} (hd : 0 < D) (hz : 0 < z)
    (hw : 9/(125*D^2) ≤ w) : 9/125*(3/z^2-2*D/z^3)-w ≤ 0 := by
  apply sub_nonpos.mpr
  apply le_trans _ hw
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (D-z)) (show 0 ≤ 2*D+z by positivity)]

/-- Input left to the catalogue and interval verifiers is explicit. -/
theorem support_list (rows : List (Fin 19 → ℤ)) (Y₀ : Row) (hy : ∀ i, 0 ≤ Y₀ i)
    (guards : ∀ a ∈ rows, (∀ i, a i = 0) ∨
      ∃ L c : Row, Compatible (fun i => (a i:ℝ)) L ∧
        (∀ i, L i ≤ c i) ∧ evalRow c Y₀ ≤ 0) :
    ∀ a ∈ rows, evalRow (fun i => (a i:ℝ)) Y₀ ≤ 0 := by
  intro a ha
  rcases guards a ha with h|⟨L,c,hc,hl,hv⟩
  · exact (explicitZero (a := fun i => (a i : ℝ)) (fun i => by simp [h i]) Y₀).le
  · exact transfer ((halfLines _ _).mpr hc) hl hy hv

#check Unified.Theory07.cert_perturb
#print axioms Unified.Theory07.cert_perturb
#print axioms perturb_row
#print axioms variance_row
#print axioms support_list
end CertSupport

