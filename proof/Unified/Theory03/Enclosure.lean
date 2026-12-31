import Unified.Theory03.Horner

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Unified.Theory03
open Finset

def eps : ℝ := 1 / 2^224
def down (x : ℝ) : ℝ := (⌊x * 2^224⌋ : ℝ) / 2^224
def ratio (m : ℝ) := (m-1)/(m+1)
def Z (m : ℝ) := down (ratio (down m))
def U (m : ℝ) := down (Z m ^ 2)
def lower (m : ℝ) := 2 * down (Z m * horner down (U m) 75 0)

theorem eps_pos : 0 < eps := by unfold eps; positivity

theorem down_error (x : ℝ) : 0 ≤ x-down x ∧ x-down x ≤ eps := by
  unfold down eps
  have h := Int.floor_le (x * 2^224)
  have h' := Int.lt_floor_add_one (x * 2^224)
  have hp : (0:ℝ) < 2^224 := by positivity
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr h), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp, add_comm]
  exact h'.le

theorem down_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ down x := by
  unfold down
  exact div_nonneg (by exact_mod_cast (Int.floor_nonneg.mpr (by positivity : (0:ℝ) ≤ x*2^224))) (by positivity)

theorem ratio_bounds {x : ℝ} (h : 1 ≤ x) (h' : x ≤ 2) :
    0 ≤ ratio x ∧ ratio x ≤ 1/3 := by
  have hp : 0 < x+1 := by linarith
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

theorem inputs {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    0 ≤ Z m ∧ Z m ≤ ratio m ∧ ratio m - Z m ≤ 3*eps/2 ∧
    0 ≤ U m ∧ U m ≤ ratio m ^ 2 ∧ ratio m ^ 2 - U m ≤ 2*eps := by
  have md := down_error m
  have dm : down m ≤ m := sub_nonneg.mp md.1
  have dl : 1 ≤ down m := by
    unfold down
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^224), one_mul]
    have h : (2:ℤ)^224 ≤ ⌊m * 2^224⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact_mod_cast h
  have p : 0 < m+1 := by linarith
  have q : 0 < down m+1 := by linarith
  have a := ratio_bounds dl (dm.trans hm')
  have b := ratio_bounds hm hm'
  have eq : ratio m - ratio (down m) = 2*(m-down m)/((m+1)*(down m+1)) := by
    unfold ratio
    field_simp
    ring
  have hd : 4 ≤ (m+1)*(down m+1) := by nlinarith
  have r0 : 0 ≤ ratio m - ratio (down m) := by
    rw [eq]
    exact div_nonneg (by linarith) (by linarith)
  have r1 : ratio m - ratio (down m) ≤ eps/2 := by
    rw [eq]
    apply (div_le_iff₀ (mul_pos p q)).mpr
    linarith [mul_le_mul_of_nonneg_left hd eps_pos.le, md.2]
  have ze : 0 ≤ ratio (down m) - Z m ∧ ratio (down m) - Z m ≤ eps :=
    down_error _
  have z0 : 0 ≤ Z m := down_nonneg a.1
  have z1 : Z m ≤ ratio m := by linarith [ze.1]
  have z2 : ratio m - Z m ≤ 3*eps/2 := by linarith [ze.2]
  have ue : 0 ≤ Z m ^ 2 - U m ∧ Z m ^ 2 - U m ≤ eps := down_error _
  refine ⟨z0,z1,z2,down_nonneg (sq_nonneg _),?_,?_⟩
  · nlinarith [ue.1]
  · have hs : ratio m + Z m ≤ 2/3 := by linarith [b.2]
    linarith only [ue.2, mul_le_mul z2 hs (by linarith : 0 ≤ ratio m + Z m)
      (by linarith [eps_pos] : 0 ≤ 3*eps/2)]

theorem exact_sum (w : ℝ) (n j : ℕ) :
    horner id w n j = ∑ i ∈ range n, w^i * coeff (j+i) := by
  induction n generalizing j with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, id_eq, ih, sum_range_succ', mul_sum]
    simp only [pow_zero, one_mul, add_zero]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show j+1+i = j+(i+1) by omega, pow_succ]
    ring

theorem series_tail {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    let z := ratio m
    let a := horner id (z^2) 75 0
    0 ≤ Real.log m - 2*z*a ∧ Real.log m - 2*z*a ≤ (1/3:ℝ)^150 := by
  let z := ratio m
  obtain ⟨hz,hz'⟩ := ratio_bounds hm hm'
  have hz1 : z < 1 := by unfold z; linarith
  have back : (1+z)/(1-z) = m := by
    rw [div_eq_iff (by linarith : 1-z ≠ 0)]
    have h : z*(m+1) = m-1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have s : (∑ i ∈ range 75, z^(2*i+1)/(2*(i:ℝ)+1)) =
      z * horner id (z^2) 75 0 := by
    rw [exact_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ, pow_mul, zero_add, coeff]
    ring
  have lo := Real.sum_range_le_log_div hz hz1 75
  have hi := Real.log_div_le_sum_range_add hz hz1 75
  rw [back,s] at lo hi
  have hsq : z^2 ≤ 1/9 := by unfold z; nlinarith
  have hp : z^151 ≤ (1/3:ℝ)^151 := pow_le_pow_left₀ hz hz' _
  have ht : z^(2*75+1)/(1-z^2) ≤ (1/3:ℝ)^150/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-z^2)]
    calc
      _ ≤ (1/3:ℝ)^151 := hp
      _ ≤ (1/3:ℝ)^150/2*(8/9) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change 0 ≤ Real.log m - 2*z*horner id (z^2) 75 0 ∧
    Real.log m - 2*z*horner id (z^2) 75 0 ≤ (1/3:ℝ)^150
  constructor <;> linarith only [lo,hi,ht]

theorem tail {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    let z := ratio m
    let a := horner id (z^2) 75 0
    0 ≤ Real.log m - 2*z*a ∧ Real.log m - 2*z*a ≤ eps := by
  obtain ⟨l,r⟩ := series_tail hm hm'
  exact ⟨l,r.trans (by norm_num [eps])⟩

theorem down_formula (x : ℝ) : down x = eps * (⌊x/eps⌋ : ℝ) := by
  have h : x / eps = x * 2^224 := by rw [eps, div_div_eq_mul_div, div_one]
  rw [h, down, eps, div_eq_mul_one_div, mul_comm]

theorem rounded_log_horner {m e u : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2)
    (he : 0 ≤ e) (hu : 0 ≤ u) (huw : u ≤ ratio m ^ 2)
    (hg : ratio m ^ 2 - u ≤ 2*e) (b p q : ℕ → ℝ) (base : b 75 = 0)
    (hmul : ∀ j < 75, 0 ≤ u*b (j+1)-p j ∧ u*b (j+1)-p j ≤ e)
    (hr : ∀ j < 75, 0 ≤ coeff j-q j ∧ coeff j-q j ≤ e)
    (hbrec : ∀ j < 75, b j = p j + q j) (j : ℕ) (hj : j ≤ 75) :
    let err := horner id (ratio m ^ 2) (75-j) j - b j
    0 ≤ err ∧ err ≤ 5*e := by
  obtain ⟨l,r⟩ := ratio_bounds hm hm'
  have hw : ratio m ^ 2 ≤ 1/9 := by nlinarith
  exact (rounded_inner he hu hw huw hg b p q base hmul hr hbrec j hj).2.2

theorem downward_log_enclosure {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    0 ≤ Real.log m - lower m ∧ Real.log m - lower m ≤ 64*eps := by
  obtain ⟨z0,z1,z2,u0,u1,u2⟩ := inputs hm hm'
  obtain ⟨h0,h1⟩ := ratio_bounds hm hm'
  have hw : ratio m ^ 2 ≤ 1/9 := by nlinarith
  obtain ⟨a0,a1,d0,d1⟩ := rounded_horner down down_error u0 hw u1 u2 75 0
  obtain ⟨t0,t1⟩ := tail hm hm'
  obtain ⟨f0,f1⟩ := down_error (Z m * horner down (U m) 75 0)
  have y0 := mul_nonneg (sub_nonneg.mpr z1) a0
  have y1 := mul_le_mul z2 a1 a0 (by linarith [eps_pos] : 0 ≤ 3*eps/2)
  have x0 := mul_nonneg z0 d0
  have x1 := mul_le_mul (z1.trans h1) d1 d0 (by norm_num : (0:ℝ) ≤ 1/3)
  unfold lower
  constructor
  · linarith only [t0,y0,x0,f0]
  · linarith only [t1,y1,x1,f1,eps_pos]

def upper (m : ℝ) := lower m + 64*eps

theorem log_interval {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) (k : ℤ) :
    Real.log ((2:ℝ)^k * m) ∈ Set.Icc
      (lower m + k * (if k < 0 then upper 2 else lower 2))
      (upper m + k * (if k < 0 then lower 2 else upper 2)) := by
  have env {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
      lower x ≤ Real.log x ∧ Real.log x ≤ upper x := by
    obtain ⟨a,b⟩ := downward_log_enclosure hx hx'
    unfold upper
    constructor <;> linarith
  obtain ⟨a,b⟩ := env hm hm'
  obtain ⟨c,d⟩ := env (x := 2) (by norm_num) le_rfl
  rw [Real.log_mul (by positivity) (by linarith), Real.log_zpow, add_comm _ (Real.log m), Set.mem_Icc]
  by_cases hk : k < 0
  · have hn : (k : ℝ) ≤ 0 := by exact_mod_cast hk.le
    simp only [ite_eq_left hk]
    exact ⟨add_le_add a (mul_le_mul_of_nonpos_left d hn),
      add_le_add b (mul_le_mul_of_nonpos_left c hn)⟩
  · have hn : (0 : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
    simp only [ite_eq_right hk]
    exact ⟨add_le_add a (mul_le_mul_of_nonneg_left c hn),
      add_le_add b (mul_le_mul_of_nonneg_left d hn)⟩

theorem positive_log_interval {x : ℝ} (hx : 0 < x) :
    ∃ (k : ℤ) (m : ℝ), 1 ≤ m ∧ m < 2 ∧ x = 2^k*m ∧
      Real.log x ∈ Set.Icc
        (lower m + k * (if k < 0 then upper 2 else lower 2))
        (upper m + k * (if k < 0 then lower 2 else upper 2)) := by
  obtain ⟨k,hl,hu⟩ := exists_mem_Ico_zpow hx (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (2:ℝ)^k := by positivity
  have l : 1 ≤ x/2^k := (le_div_iff₀ hp).mpr (by simpa using hl)
  have u : x/2^k < 2 := (div_lt_iff₀ hp).mpr (by
    rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact hu)
  have eq : (2:ℝ)^k*(x/2^k) = x := mul_div_cancel₀ _ hp.ne'
  refine ⟨k,x/2^k,l,u,eq.symm,?_⟩
  simpa only [eq] using log_interval l u.le k

#print axioms eps_pos
#print axioms down_error
#print axioms down_nonneg
#print axioms ratio_bounds
#print axioms series_tail
#print axioms down_formula
#print axioms rounded_log_horner
#print axioms positive_log_interval
#print axioms inputs
#print axioms exact_sum
#print axioms tail
#print axioms downward_log_enclosure
#print axioms log_interval
end Unified.Theory03
