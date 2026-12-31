import Unified.DotTakeover.OrdinaryWindowDyadic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow

def dyad (j : ℕ) : ℝ := (1/2:ℝ)^(j+1)
def scale (N j : ℕ) : ℝ := if j ≤ N then dyad j else 0

theorem dyad_pos (j : ℕ) : 0 < dyad j := by unfold dyad; positivity
theorem dyad_le_half (j : ℕ) : dyad j ≤ 1/2 := by
  unfold dyad
  rw [pow_succ]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
theorem dyad_succ (j : ℕ) : dyad (j+1) = dyad j/2 := by
  unfold dyad
  rw [pow_succ]; ring

theorem dyad_last {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2) :
    ∃ N : ℕ, u ≤ dyad N ∧ dyad N < 2*u := by
  obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near (x:=1/(2*u)) (y:=2)
    ((le_div_iff₀ (by positivity : 0 < 2*u)).mpr (by linarith)) (by norm_num : (1:ℝ)<2)
  refine ⟨N,?_,?_⟩
  · unfold dyad
    rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
    have h := (le_div_iff₀ (by positivity : 0 < 2*u)).mp hN
    rw [pow_succ]
    nlinarith only [h]
  · unfold dyad
    rw [div_pow,one_pow,div_lt_iff₀ (by positivity)]
    have h := (div_lt_iff₀ (by positivity : 0 < 2*u)).mp hN'
    simpa only [mul_comm] using h

theorem scale_pos {N j : ℕ} (h : j ≤ N) : 0 < scale N j := by
  simp only [scale,if_pos h]; exact dyad_pos _
theorem scale_next_lt {N j : ℕ} (h : j ≤ N) : scale N (j+1) < scale N j := by
  by_cases h' : j+1 ≤ N
  · rw [scale,if_pos h',scale,if_pos h,dyad_succ]; linarith [dyad_pos j]
  · simp only [scale,if_pos h,if_neg h']; exact dyad_pos _
theorem dyad_start_ge {N j : ℕ} {u : ℝ} (hN : u ≤ dyad N) (hj : j ≤ N) : u ≤ dyad j := by
  exact hN.trans (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (Nat.succ_le_succ hj))

theorem next_window_bound {N j : ℕ} {u σ C : ℝ} (hu : 0 < u) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hj : j ≤ N) (hN : dyad N < 2*u) :
    (if j+1 ≤ N then C*(u/dyad (j+1))^σ else 1) ≤
      C*2^σ*(u/dyad j)^σ := by
  by_cases h : j+1 ≤ N
  · rw [if_pos h,dyad_succ,show u/(dyad j/2) = 2*(u/dyad j) by ring,
      Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity [dyad_pos j])]
    simp [mul_assoc]
  · rw [if_neg h]
    have hjN : j = N := by omega
    subst j
    have hp : 1 ≤ 2*(u/dyad N) := by
      rw [show 2*(u/dyad N) = (2*u)/dyad N by ring]
      exact (le_div_iff₀ (dyad_pos N)).mpr (by simpa using hN.le)
    have hp' := Real.one_le_rpow hp hσ.le
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity [dyad_pos N])] at hp'
    calc _ ≤ 2^σ*(u/dyad N)^σ := hp'
         _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity [dyad_pos N]) hC

theorem geometric_dyad {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∑ j ∈ Finset.range N, (dyad j)^p ≤ 1/(1-(1/2:ℝ)^p) := by
  let q := (1/2:ℝ)^p
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  have he (j : ℕ) : (dyad j)^p = q^(j+1) := by
    unfold dyad q
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)),mul_comm,Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)),Real.rpow_natCast]
  simp_rw [he]
  calc
    _ ≤ ∑ j ∈ Finset.range N, q^j := Finset.sum_le_sum (fun j _ => by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq.le _) hq'.le)
    _ ≤ _ := by
      change _ ≤ 1/(1-q)
      apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
      rw [geom_sum_mul_neg]
      linarith [pow_nonneg hq.le N]

theorem finite_iteration (I δ e : ℕ → ℝ) {N : ℕ}
    (hI : ∀ j ≤ N, 0 ≤ I j) (hd : ∀ j < N, 0 ≤ δ j) (he : ∀ j < N, 0 ≤ e j)
    (step : ∀ j < N, I (j+1) ≤ (1+δ j)*I j+e j) :
    I N ≤ Real.exp (∑ j ∈ Finset.range N, δ j)*(I 0+∑ j ∈ Finset.range N, e j) := by
  have h (m : ℕ) (hm : m ≤ N) :
      I m ≤ Real.exp (∑ j ∈ Finset.range m, δ j)*(I 0+∑ j ∈ Finset.range m, e j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < N := Nat.lt_of_succ_le hm
      have hsum : 0 ≤ ∑ j ∈ Finset.range m, δ j :=
        Finset.sum_nonneg (fun j hj => hd j ((Finset.mem_range.mp hj).trans hm'))
      have hfactor : 1 ≤ Real.exp (∑ j ∈ Finset.range m, δ j+δ m) := Real.one_le_exp (by linarith [hd m hm'])
      calc
        I (m+1) ≤ (1+δ m)*I m+e m := step m hm'
        _ ≤ Real.exp (δ m)*I m+e m := add_le_add
          (mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp (δ m)) (hI m hm'.le)) le_rfl
        _ ≤ Real.exp (δ m)*(Real.exp (∑ j ∈ Finset.range m, δ j)*(I 0+∑ j ∈ Finset.range m, e j))+e m :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hm'.le) (Real.exp_nonneg _)) le_rfl
        _ ≤ Real.exp (∑ j ∈ Finset.range (m+1), δ j)*(I 0+∑ j ∈ Finset.range (m+1), e j) := by
          rw [Finset.sum_range_succ,Finset.sum_range_succ,Real.exp_add]
          have hmul := le_mul_of_one_le_left (he m hm') hfactor
          rw [Real.exp_add] at hmul
          nlinarith only [hmul]
  exact h N le_rfl

theorem entropy_translate {H : ℝ → ℝ} (mono : Monotone H) {B : ℝ}
    (h0 : ∀ t, 0 ≤ H t) (hB : ∀ t, H t ≤ B)
    {a d : ℝ} (hd : 0 ≤ d) :
    (∫ t in Icc (5/4:ℝ) (3/2), H (t+a+d)-H (t+a)) ≤ B*d := by
  rcases eq_or_lt_of_le hd with h|h
  · simp [← h]
  let f := fun t : ℝ => H (t+a)
  have hf : Monotone f := fun x y hxy => mono (show x+a ≤ y+a by linarith)
  have hs := (hf.monotoneOn (Icc (5/4:ℝ) (3/2+d))).intervalIntegral_slope_le
    (a:=5/4) (b:=3/2) (c:=d) (by norm_num) h.le
  simp only [slope,add_sub_cancel_left,vsub_eq_sub,smul_eq_mul,intervalIntegral.integral_const_mul] at hs
  rw [← div_eq_inv_mul] at hs
  have he := (div_le_iff₀ h).mp hs
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (5/4:ℝ) ≤ 3/2)]
  have hbound : f (3/2+d)-f (5/4) ≤ B := by dsimp [f]; linarith [hB (3/2+d+a),h0 (5/4+a)]
  have he' := he.trans (mul_le_mul_of_nonneg_right hbound h.le)
  convert he' using 1 <;> simp [f,add_assoc,add_comm,add_left_comm]

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.dyad_last
#print axioms Unified.DotTakeover.EarlyWindow.next_window_bound
#print axioms Unified.DotTakeover.EarlyWindow.geometric_dyad
#print axioms Unified.DotTakeover.EarlyWindow.finite_iteration
#print axioms Unified.DotTakeover.EarlyWindow.entropy_translate
