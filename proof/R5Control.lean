import R5Events
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

theorem chain (Z : ℕ → ℝ) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hL : 0 ≤ L) {n : ℕ} (hn : n ≤ N) (h0 : Z n ≤ L)
    (hs : ∀ i, n ≤ i → i < N → Z (i+1) ≤ Z i + (1+Z i)*(K*θ^(i-n))) :
    Z N ≤ (1+L)*Real.exp (K/(1-θ)) := by
  have step (j : ℕ) (hj : n+j ≤ N) :
      1+Z (n+j) ≤ (1+L)*Real.exp (K*(1-θ^j)/(1-θ)) := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have h := hs (n+j) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at h
      have hx : K*(1-θ^(j+1))/(1-θ) = K*(1-θ^j)/(1-θ) + K*θ^j := by
        have hne : 1-θ ≠ 0 := by linarith
        rw [pow_succ]
        field_simp
        ring
      rw [hx,Real.exp_add,← mul_assoc]
      have hθj := pow_nonneg hθ j
      refine le_trans (b:=(1+Z (n+j))*(1+K*θ^j)) (by rw [Nat.add_succ]; nlinarith) ?_
      exact mul_le_mul (ih (by omega)) (by linarith [Real.add_one_le_exp (K*θ^j)])
        (by positivity) (by positivity)
  have hend := step (N-n) (by omega)
  rw [Nat.add_sub_of_le hn] at hend
  have he : K*(1-θ^(N-n))/(1-θ) ≤ K/(1-θ) := by
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hK (sub_le_self _ (pow_nonneg hθ _))) (by linarith)
  exact (show Z N ≤ 1+Z N by linarith).trans (hend.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)))

theorem successful (hb : 0 < b) (hb' : b < 1)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hL : 0 ≤ L)
    {u : ℝ≥0} (ht : 1 ≤ (u:ℝ)) {y : ℝ} {z : Ω}
    (hz : z ∈ prefixEvent (tests U b k L K θ u y) N) :
    let V := U (u - (b^N).toNNReal) z
    zoom (b^N) k y V ∈ box L ∧ ∀ i ≤ N,
      (b^i)^(-k) * Localized.heat V (127*b^i+b^N) y ≤ (1+L)*Real.exp (K/(1-θ)) := by
  have mem (i) (hi : i ≤ N) : z ∈ atBox U b k L u y i := by
    cases i with
    | zero => exact hz 0 hi
    | succ i => exact (hz _ hi).1
  have he : clock b u N = u - (b^N).toNNReal := by
    apply NNReal.eq
    rw [clock_value hb hb' ht,NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr
      ((pow_le_one₀ hb.le hb'.le).trans ht)),Real.coe_toNNReal _ (pow_pos hb _).le]
  dsimp only
  rw [← he]
  refine ⟨mem N le_rfl,?_⟩
  intro n hn
  refine chain (fun j => Rtest U b k u y n j z) hK hθ hθ' hL hn ?_ ?_
  · have h := (mem n hn).2
    rw [eval_zoom _ (pow_pos hb n) (by norm_num : (0:ℝ)<128)] at h
    unfold Rtest
    rwa [show 127*b^n+b^n = 128*b^n by ring]
  · intro i hi hi'
    exact Set.mem_iInter.mp (Set.mem_iInter.mp (hz (i+1) hi').2 n) hi

#print axioms successful
end RectangleScreen
