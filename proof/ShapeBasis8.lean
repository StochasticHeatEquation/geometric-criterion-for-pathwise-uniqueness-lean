import Dual8
noncomputable section
namespace L29Shape
open CertSign CertBoxes CertLiteral Set Real MeasureTheory SHEUnified.R1
open Finset
open L29Dual (F)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev transform := L29Dual.R
def poly17 (b : Box) (j : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range 18, Polynomial.C (c b j k * ((17:ℕ).choose k:ℝ)) *
    (Polynomial.X ^ k * (1-Polynomial.X)^(17-k))

theorem degree (b : Box) (j : ℕ) : (poly17 b j).natDegree ≤ 17 := by
  unfold poly17
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have he : (1-Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have ha : ((Polynomial.X : Polynomial ℝ)^k).natDegree ≤ k :=
    Polynomial.natDegree_pow_le.trans (by simp)
  have hb : ((1-Polynomial.X : Polynomial ℝ)^(17-k)).natDegree ≤ 17-k :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ he).trans (by simp))
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add ha hb).trans
    (by have := mem_range.mp hk; omega))

def asFun (p : Polynomial ℝ) : ℝ → ℝ := fun v => p.eval v

theorem poly_value (b : Box) (j : ℕ) : asFun (poly17 b j) = poly (c b j) := by
  funext v
  simp only [asFun,poly17,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,poly,basis]
  apply sum_congr rfl
  intro k _
  ring

-- Generalized from the integral estimate in L18 ActualSign.
theorem integrable_D (f : ℝ → ℝ) (hj : ContDiff ℝ 1 f) (i : ℕ) (hi : i < 35) {x β v : ℝ} (h : InBox (box i) x β)
    (hv : v ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun s => paperKernel x β s * shift (D f) v s) (Ioi 0) := by
  obtain ⟨hx,hb⟩ := domain i hi h
  have hc := (paper_kernel_moments (x := x) (β := β) hx hb).1
  have hD : Continuous (D f) := by
    have hd' := hj.continuous_deriv le_rfl
    have hj' := hj.continuous
    unfold D
    fun_prop
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (hD.norm.continuousOn (s := Icc (0:ℝ) 1))
  have ha : Continuous (den v) := by unfold den; fun_prop
  have hat : Continuous (arg v) :=
    (continuous_const.mul continuous_exp).div ha (fun s => (den_pos hv s).ne')
  have hs : Continuous (shift (D f) v) :=
    ((ha.inv₀ (fun s => (den_pos hv s).ne')).pow 6).mul (hD.comp hat)
  have hk : ContinuousOn (paperKernel x β) (Ioi 0) := by
    apply (Unified.Local19.kernel0_cont (x := x) (β := β) hx hb).congr
    intro s hs'
    exact paper_kernel_eq hx hb hs'
  refine (Integrable.mul_const hc M).mono'
    ((hk.mul hs.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
  rw [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he : 1 ≤ den v s := by
    unfold den
    nlinarith [hv.1,one_le_exp_iff.mpr (le_of_lt hs')]
  have ht : (den v s)⁻¹ ^ 6 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (den_pos hv s).le) (inv_le_one_of_one_le₀ he)
  unfold shift
  rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (den_pos hv s).le) 6)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans ?_
  exact (Real.norm_eq_abs _).ge.trans (hM ⟨arg v s,arg_mem hv s,rfl⟩)


theorem transform_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (i : ℕ) (hi : i < 35) {x β v : ℝ} (h : InBox (box i) x β)
    (hv : v ∈ Icc (0:ℝ) 1) :
    transform x β (f+g) v = transform x β f v + transform x β g v := by
  have hd : D (f+g) = D f + D g := by
    funext t
    simp only [D,Pi.add_apply,deriv_add (hf.differentiable (by norm_num) t) (hg.differentiable (by norm_num) t)]
    ring
  have hs : (fun s => paperKernel x β s * shift (D (f+g)) v s) =
      (fun s => paperKernel x β s * shift (D f) v s + paperKernel x β s * shift (D g) v s) := by
    funext s
    simp only [hd,shift,Pi.add_apply,mul_add]
  unfold transform L29Dual.R
  rw [hs,integral_add (integrable_D f hf i hi h hv) (integrable_D g hg i hi h hv),Pi.add_apply]
  ring

-- A vector of continuous extensions at the eight slots of the paper's J-list.
def Quotients (S B J P : ℝ → ℝ) (q : Fin 8 → ℝ → ℝ) :=
  ∀ k, Continuous (q k) ∧ ∀ v, v*q k v =
    (1-v)*(![D S,D (D S),D B,J,D J,D (D J),D P,D (D P)] k v)

def Q (b : Box) (k : Fin 8) := CertLiteral.eval (J19 b k)

theorem quotient_spec (i : Fin 35) :
    Quotients (poly (c (box i) 0)) (poly (c (box i) 1))
      (poly (c (box i) 3)) (poly (c (box i) 4)) (Q (box i)) :=
  fun k => J_spec i i.isLt k

def sigma (x k : ℝ) := if x ≤ 2/5 then 1-k else 9*k-13/2

theorem parameter {α j : ℝ} (ha : 1 < α) (hu : α ≤ 2)
    (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2)
    (hk : √(3/2)-1/2 ≤ (3-α)/(2*(α-j))) (hk' : (3-α)/(2*(α-j)) < 1) :
    let k := (3-α)/(2*(α-j))
    let x := (2*k+1)⁻¹
    let β := j-1
    1/3 ≤ x ∧ x ≤ 1633/4000 ∧ 0 ≤ β ∧ β ≤ (1-2*x)/(1-x) ∧
    (2-β)*x = α-j ∧ (2-β)*x+β = α-1 ∧
    (1/x-1)/2 = k ∧ CertRows.shape x = k+sigma x k := by
  intro k x β
  have hd : 0 < α-j := by linarith
  have hp : 0 < k := div_pos (by linarith) (by positivity)
  have he : 0 < 2*k+1 := by positivity
  have hl : 1/3 ≤ x := by
    unfold x; rw [← one_div,div_le_div_iff₀ (by norm_num) he]
    change k < 1 at hk'
    linarith
  have hr : x ≤ 1633/4000 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)
    have ht : (4000:ℝ)/3266 ≤ √(3/2) := by
      nlinarith [Real.sqrt_nonneg (3/2)]
    change √(3/2)-1/2 ≤ k at hk
    unfold x
    rw [← one_div,div_le_div_iff₀ he (by norm_num)]
    linarith
  have heq : (2-β)*x = α-j := by
    unfold x β
    rw [← div_eq_mul_inv,div_eq_iff he.ne']
    unfold k
    field_simp
    ring
  have ep : (2-β)*x+β = α-1 := by rw [heq]; unfold β; ring
  have ek : (1/x-1)/2 = k := by unfold x; rw [one_div,inv_inv]; ring
  refine ⟨hl,hr,by unfold β; linarith,?_,heq,ep,ek,?_⟩
  · rw [le_div_iff₀ (by linarith : 0 < 1-x)]
    linarith only [ep,hu]
  · unfold CertRows.shape sigma
    rw [ek]
    split <;> ring

#print axioms degree
#print axioms transform_add
#print axioms quotient_spec
#print axioms parameter
end L29Shape
