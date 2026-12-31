import HeatDescent

/- Polynomial descent suffices for the fixed negative power appearing in
the square of the spectral envelope. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {γ z C : ℝ} {n : ℕ}

theorem enoughBands (hg : γ < 1) : ∃ n : ℕ, (32:ℝ) ≤ (n:ℝ)*(1-γ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (32/(1-γ))
  exact ⟨n,(div_le_iff₀ (by linarith : 0 < 1-γ)).mp hn⟩

noncomputable def inversePrice (C : ℝ) (n : ℕ) :=
  (2+(8*((n:ℝ)+1)*C)^n)*(2:ℝ)^(32:ℝ)

theorem descentOrder (hz : 1 ≤ z) (hc : 0 ≤ C) (hg : 0 ≤ γ)
    (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ)) :
    (C*(1+z^γ)/(z/(4*((n:ℝ)+1))))^n ≤
      (8*((n:ℝ)+1)*C)^n * ((1+z)/2)^(-32:ℝ) := by
  have pz := zero_lt_one.trans_le hz
  have e : C*(1+z^γ)/(z/(4*((n:ℝ)+1))) ≤ 8*((n:ℝ)+1)*C*z^(γ-1) := by
    rw [Real.rpow_sub_one pz.ne']
    have b : 1+z^γ ≤ 2*z^γ := by linarith [Real.one_le_rpow hz hg]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b hc)
      (by positivity : 0 ≤ z/(4*((n:ℝ)+1)))).trans_eq ?_
    field_simp
    ring
  refine (pow_le_pow_left₀ (by positivity) e n).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast pz.le]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hz (show (γ-1)*n ≤ -32 by nlinarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))) (by positivity)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → ℝ}

theorem inverseMoment (hz : 0 ≤ z) (hc : 0 ≤ C) (hg : 0 ≤ γ)
    (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ)) (my : Measurable Y) (mz : Measurable Z)
    (pz : ∀ w, 0 ≤ Z w) (dom : ∀ w, Y w ≤ Z w)
    (tail : 0 < z → P.real {w | Y w ≤ z/2} ≤ (C*(1+z^γ)/(z/(4*((n:ℝ)+1))))^n) :
    Integrable (fun w => (1+Z w)^(-32:ℝ)) P ∧
    (∫ w, (1+Z w)^(-32:ℝ) ∂P) ≤ inversePrice C n * (1+z)^(-32:ℝ) := by
  let B := {w | Y w ≤ z/2}
  let r := ((1+z)/2)^(-32:ℝ)
  let a := (8*((n:ℝ)+1)*C)^n
  have ha : 0 ≤ a := by unfold a; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have mb : MeasurableSet B := measurableSet_le my measurable_const
  have b : P.real B ≤ (1+a)*r := by
    rcases le_total z 1 with h|h
    · have up : P.real B ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq (by simp)
      exact up.trans (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right ha)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith) (by norm_num)))
    exact (tail (zero_lt_one.trans_le h)).trans ((descentOrder h hc hg hn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr))
  have lo (w) : 0 ≤ (1+Z w)^(-32:ℝ) := Real.rpow_nonneg (by linarith [pz w]) _
  have up (w) : (1+Z w)^(-32:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (pz w)) (by norm_num)
  have i : Integrable (fun w => (1+Z w)^(-32:ℝ)) P := by
    apply (integrable_const (μ:=P) (1:ℝ)).mono'
      ((mz.const_add _).pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun w => by rw [Real.norm_of_nonneg (lo w)]; exact up w
  have j := (integrable_const (μ:=P) (1:ℝ)).indicator mb
  refine ⟨i,(integral_mono i (j.add (integrable_const r)) ?_).trans ?_⟩
  · intro w
    simp only [Pi.add_apply]
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      exact (up w).trans (le_add_of_nonneg_right hr)
    rw [indicator_of_notMem hw,zero_add]
    have lt : z/2 < Y w := lt_of_not_ge hw
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [dom w]) (by norm_num)
  · rw [integral_add' j (integrable_const _),integral_indicator mb,setIntegral_const,
      smul_eq_mul,mul_one,integral_const,probReal_univ,one_smul]
    refine (add_le_add_left b r).trans_eq ?_
    unfold r inversePrice a
    rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul]
    ring

end CriticalGeometry
