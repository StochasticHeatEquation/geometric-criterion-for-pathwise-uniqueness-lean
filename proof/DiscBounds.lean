import DiscRows
open CertStream Unified.Local19 Finset Metric
noncomputable section
namespace CertDisc
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
def K (x : ℂ) := (1/x-1)/2
def A (r : Bool) (x : ℂ) := if r then 10*K x-13/2 else 1
def D (x y : ℂ) := (2-y)*x
def W (r : Bool) (j i : ℕ) (x y : ℂ) :=
  atom (1-y) (D x y) (A r x) (K x) (D x y+y) (1+(D x y+y)) j i

structure Safe (x y : ℂ) : Prop where
  xlo : 4/75 ≤ ‖x‖
  z : ‖1-y‖ ≤ 1.8
  beta : ‖y‖ ≤ 1.3
  dlo : 0.08 ≤ ‖D x y‖
  dhi : ‖D x y‖ ≤ 1.4

theorem ballNorm {a : ℝ} {z : ℂ} {δ : ℝ} (h : z ∈ ball (a:ℂ) δ)
    (ha : 0 ≤ a) : a-δ ≤ ‖z‖ ∧ ‖z‖ ≤ a+δ := by
  have e := abs_le.mp ((abs_norm_sub_norm_le z (a:ℂ)).trans (show ‖z-(a:ℂ)‖ ≤ δ by rw [← dist_eq_norm]; exact (mem_ball.mp h).le))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at e
  constructor <;> linarith

theorem safeX {x y : ℝ} (hx : x ∈ globalX.interval) (hy : y ∈ globalBeta.interval)
    {z : ℂ} (h : z ∈ ball (x:ℂ) 0.28) : Safe z y := by
  change x ∈ Set.Icc (1/3:ℝ) (1633/4000) at hx
  change y ∈ Set.Icc (0:ℝ) (1/2) at hy
  obtain ⟨l,u⟩ := ballNorm h (by linarith [hx.1])
  have a : ‖(1:ℂ)-y‖ = 1-y := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hy.2])]
  have b : ‖(y:ℂ)‖ = y := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
  have c : ‖(2:ℂ)-y‖ = 2-y := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hy.2])]
  have hl : 4/75 ≤ ‖z‖ := by linarith [hx.1]
  have hr : ‖z‖ ≤ 0.69 := by linarith [hx.2]
  refine ⟨hl,by linarith [hy.1],by linarith [hy.2],?_,?_⟩
  · rw [D,norm_mul,c]
    refine le_trans (show (0.08:ℝ) ≤ 1.5*(4/75) by norm_num) ?_
    gcongr <;> linarith [hy.2]
  · rw [D,norm_mul,c]
    refine le_trans ?_ (show (2*0.69:ℝ) ≤ 1.4 by norm_num)
    gcongr <;> linarith [hy.1]

theorem safeY {x y : ℝ} (hx : x ∈ globalX.interval) (hy : y ∈ globalBeta.interval)
    {z : ℂ} (h : z ∈ ball (y:ℂ) 0.8) : Safe x z := by
  change x ∈ Set.Icc (1/3:ℝ) (1633/4000) at hx
  change y ∈ Set.Icc (0:ℝ) (1/2) at hy
  have a : ‖(x:ℂ)‖ = x := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hx.1])]
  have e : ‖z‖ ≤ 1.3 := by linarith [(ballNorm h hy.1).2,hy.2]
  have q : ‖(1:ℂ)-z‖ ≤ 1.8 := by
    have d := norm_add_le ((1:ℂ)-y) ((y:ℂ)-z)
    rw [sub_add_sub_cancel,← dist_eq_norm (y:ℂ) z,dist_comm] at d
    have c : ‖(1:ℂ)-y‖ = 1-y := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hy.2])]
    linarith [mem_ball.mp h,hy.1]
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  have l : 0.7 ≤ ‖2-z‖ := by linarith [norm_sub_norm_le (2:ℂ) z]
  have u : ‖2-z‖ ≤ 3.3 := by linarith [norm_sub_le (2:ℂ) z]
  refine ⟨by linarith [hx.1],q,e,?_,?_⟩
  · rw [D,norm_mul,a]
    refine le_trans (show (0.08:ℝ) ≤ 0.7*(1/3) by norm_num) ?_
    gcongr <;> linarith [hx.1]
  · rw [D,norm_mul,a]
    refine le_trans ?_ (show (3.3*0.41:ℝ) ≤ 1.4 by norm_num)
    gcongr <;> linarith [hx.1,hx.2]

theorem bounds {x y : ℂ} (g : Safe x y) (r : Bool) {j : ℕ} (hj : j < 15) :
    (∑ i : Fin 9, ‖W r j i x y‖) ≤ 250 ∧
    (∑ i : Fin 8, ‖W r j (9+i.val) x y‖) ≤ 40 := by
  have k : ‖K x‖ ≤ 10 := by
    have h : ‖1/x‖ ≤ 75/4 := by
      rw [norm_div,norm_one,div_le_iff₀ (by linarith [g.xlo])]
      linarith [g.xlo]
    rw [K,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith [norm_sub_le (1/x) (1:ℂ),show ‖(1:ℂ)‖ = 1 by norm_num]
  have a : ‖A r x‖ ≤ 107 := by
    unfold A
    split
    · refine (norm_sub_le _ _).trans ?_
      norm_num [norm_mul,norm_div] <;> linarith
    · norm_num
  have p : ‖D x y+y‖ ≤ 2.7 := (norm_add_le _ _).trans (by linarith [g.dhi,g.beta])
  have h : ‖1+(D x y+y)‖ ≤ 3.7 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  exact both _ _ _ _ _ _ g.z g.dhi g.dlo a k p h _ hj
#print axioms safeX
#print axioms safeY
#print axioms bounds
end CertDisc
