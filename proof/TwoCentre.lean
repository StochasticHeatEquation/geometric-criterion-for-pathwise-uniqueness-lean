import ComparisonInputs

/- Exploratory two-centre summation using only adjacent ratios 1/2.
The weights, restart law and conditional spatial decorrelation remain explicit. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

theorem expStep {d R h c : ℝ} (hd : 0 < d) (dr : d ≤ R) (hh : 0 < h) (hc : 0 < c) :
    Real.exp (-(c*R/h)) ≤ h / (c*d) := by
  have a := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dr hc.le) hh.le).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c*R/h)))
  rw [Real.exp_neg]
  simpa only [inv_div] using inv_anti₀ (by positivity) a

noncomputable def stepBudget (B c ρ : ℝ) := B * (2:ℝ)^(1-ρ) / (c * (2^(1-ρ)-1))

theorem stepBudgetNonneg {B c ρ : ℝ} (hb : 0 ≤ B) (hc : 0 < c) (hr : ρ < 1) :
    0 ≤ stepBudget B c ρ := by
  have p := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (sub_pos.mpr hr)
  exact div_nonneg (by positivity) (mul_nonneg hc.le (sub_nonneg.mpr p.le))

theorem stepBudgetCovers {B c ρ d R h : ℝ} (hb : 0 ≤ B) (hc : 0 < c) (hr : ρ < 1)
    (hd : 0 < d) (dr : d ≤ R) (hh : 0 < h) :
    B * (2*h)^(-ρ) * Real.exp (-(c*R/(2*h))) + stepBudget B c ρ * h^(1-ρ)/d ≤
      stepBudget B c ρ * (2*h)^(1-ρ)/d := by
  have e := expStep hd dr (show 0 < 2*h by positivity) hc
  refine (add_le_add_left (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ B * (2*h)^(-ρ)))
    _).trans_eq ?_
  have p := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (sub_pos.mpr hr)
  have q : (2:ℝ)^(1-ρ)-1 ≠ 0 := (sub_pos.mpr p).ne'
  have id : (2*h)^(-ρ) * (2*h) = (2*h)^(1-ρ) := by
    rw [sub_eq_add_neg, Real.rpow_add (by positivity : 0 < 2*h),Real.rpow_one,mul_comm]
  rw [← mul_div_assoc, mul_assoc B, id, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hh.le]
  unfold stepBudget
  field_simp
  ring

theorem rpowHalf {ρ d : ℝ} (hd : 0 < d) :
    (d/2)^(-ρ) = 2^ρ * d^(-ρ) := by
  rw [Real.div_rpow hd.le (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]

/-- After multiplying the Gaussian tail by the cost of a dyadic step,
the budget K h^(1-ρ) / d pays exactly for the sum of finer-scale steps. -/
theorem pairBarrier {M B c ρ d R a : ℝ} {U : ℝ → ℝ}
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hc : 0 < c) (hp : 0 < ρ) (hr : ρ < 1)
    (hd : 0 < d) (da : d ≤ a) (dr : d ≤ R)
    (point : ∀ s : ℝ, 0 < s → s ≤ a → U s ≤ M*s^(-ρ))
    (step : ∀ s : ℝ, 0 < s → s ≤ a → U (s/2) ≤ U s + B*s^(-ρ)*Real.exp (-(c*R/s)))
    (n : ℕ) {h : ℝ} (hh : 0 < h) (le : h ≤ d) (up : d ≤ 2^n * h) :
    U h + stepBudget B c ρ * h^(1-ρ)/d ≤ (M * 2^ρ + stepBudget B c ρ)*d^(-ρ) := by
  have base (h : ℝ) (h0 : 0 < h) (h1 : h ≤ d) (h2 : d ≤ 2*h) :
      U h + stepBudget B c ρ * h^(1-ρ)/d ≤ (M * 2^ρ + stepBudget B c ρ)*d^(-ρ) := by
    rw [add_mul]
    apply add_le_add
    · refine (point _ h0 (h1.trans da)).trans ?_
      rw [mul_assoc,← rpowHalf hd]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (neg_nonpos.mpr hp.le)) hm
    · rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (stepBudgetNonneg hb hc hr)
      have i := Real.rpow_le_rpow h0.le h1 (sub_nonneg.mpr hr.le)
      rw [div_le_iff₀ hd,mul_comm]
      rw [sub_eq_add_neg,Real.rpow_add hd,Real.rpow_one] at i
      exact i
  induction n generalizing h with
  | zero =>
    rw [pow_zero,one_mul] at up
    exact base h hh le (by linarith)
  | succ n ih =>
    rcases le_total d (2*h) with h2|h2
    · exact base h hh le h2
    have z := ih (show 0 < 2*h by positivity) h2 (by rw [← mul_assoc,← pow_succ]; exact up)
    have t := step (2*h) (by positivity) (h2.trans da)
    rw [mul_div_cancel_left₀ h (by norm_num : (2:ℝ) ≠ 0)] at t
    exact (add_le_add_left t _).trans (by
      rw [add_assoc]
      exact (add_le_add_right (stepBudgetCovers hb hc hr hd dr hh) _).trans z)

noncomputable def pairFactor (M B c ρ a : ℝ) :=
  (M * 2^ρ + stepBudget B c ρ) * (min 1 a)^(-ρ)

theorem pairFactorNonneg {M B c ρ a : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) (hc : 0 < c)
    (hr : ρ < 1) (ha : 0 < a) : 0 ≤ pairFactor M B c ρ a := by
  have p := stepBudgetNonneg hb hc hr
  unfold pairFactor
  positivity

/-- All starting scales h are allowed. The fixed cut at a need not be dyadic. -/
theorem dyadicPairBound {M B c ρ R a : ℝ} {U : ℝ → ℝ}
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hc : 0 < c) (hp : 0 < ρ) (hr : ρ < 1)
    (ha : 0 < a)
    (point : ∀ s : ℝ, 0 < s → s ≤ a → U s ≤ M*s^(-ρ))
    (step : ∀ s : ℝ, 0 < s → s ≤ a → U (s/2) ≤ U s + B*s^(-ρ)*Real.exp (-(c*R/s)))
    {h : ℝ} (hh : 0 < h) (le : h ≤ a) :
    U h ≤ pairFactor M B c ρ a * (min (max h R) 1)^(-ρ) := by
  let d := min 1 a * min (max h R) 1
  have hd : 0 < d := by unfold d; positivity
  have da : d ≤ a := (mul_le_of_le_one_right (le_min zero_le_one ha.le)
    (min_le_right _ _)).trans (min_le_right _ _)
  have dr : d ≤ max h R := (mul_le_of_le_one_left
    (show 0 ≤ min (max h R) 1 by positivity) (min_le_left _ _)).trans (min_le_left _ _)
  unfold pairFactor
  rw [mul_assoc,← Real.mul_rpow (by positivity : 0 ≤ min 1 a) (by positivity)]
  change U h ≤ _ * d^(-ρ)
  have k := stepBudgetNonneg hb hc hr
  by_cases large : d ≤ h
  · refine (point _ hh le).trans (mul_le_mul ?_
      (Real.rpow_le_rpow_of_nonpos hd large (neg_nonpos.mpr hp.le)) (by positivity) (by positivity))
    exact (le_mul_of_one_le_right hm (Real.one_le_rpow (by norm_num) hp.le)).trans
      (le_add_of_nonneg_right k)
  have lt := not_le.mp large
  have ds : d ≤ R := (le_max_iff.mp dr).resolve_left large
  obtain ⟨n,u⟩ := pow_unbounded_of_one_lt (d/h) (by norm_num : (1:ℝ)<2)
  exact (le_add_of_nonneg_right (by positivity)).trans
    (pairBarrier hm hb hc hp hr hd da ds point step n hh lt.le ((div_lt_iff₀ hh).mp u).le)

/-- The two covariance weights and the one-point square weight are all
among the wider spectral weights. -/
noncomputable def decorWeight (ν : FiniteMeasure ℝ) :=
  wide 256 ν + (heatMoment ν 256)^(3/4:ℝ) * (1+heatMoment ν 1)^(-8:ℝ)

noncomputable def momentWeight (ν : FiniteMeasure ℝ) :=
  (heatMoment ν 128)^(1/2:ℝ) * (1+heatMoment ν 1)^(-8:ℝ) + decorWeight ν

theorem decorWeightNonneg (ν : FiniteMeasure ℝ) : 0 ≤ decorWeight ν := by
  have a := heatMomentNonneg ν 256
  have b := heatMomentNonneg ν 1
  exact add_nonneg (wideNonneg ν 256) (by positivity)

theorem decorWeightLe (ν : FiniteMeasure ℝ) : decorWeight ν ≤ momentWeight ν := by
  have a := heatMomentNonneg ν 128
  have b := heatMomentNonneg ν 1
  exact le_add_of_nonneg_left (by positivity)

theorem squareWeightLe {Φ : FiniteMeasure ℝ → ℝ} (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ν : FiniteMeasure ℝ) : Φ ν ^ 2 ≤ momentWeight ν := by
  let z := 1 + heatMoment ν 1
  let y := heatMoment ν 128
  have py : 0 ≤ y := heatMomentNonneg _ _
  have pz : 1 ≤ z := le_add_of_nonneg_right (heatMomentNonneg _ _)
  have zp := zero_lt_one.trans_le pz
  refine (pow_le_pow_left₀ (dom ν).1 (dom ν).2 2).trans
    (le_trans ?_ (le_add_of_nonneg_right (decorWeightNonneg ν)))
  change (y^(1/4:ℝ) * z^(-8:ℝ))^2 ≤ y^(1/2:ℝ) * z^(-8:ℝ)
  rw [mul_pow,← Real.rpow_mul_natCast py,← Real.rpow_mul_natCast zp.le,
    show (1/4:ℝ) * ((2:ℕ):ℝ) = 1/2 by norm_num]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le pz (by norm_num))
    (by positivity)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α γ k ρ T M A c h x y : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ}

/-- The spectral estimate on three individual weights at a single centre.
No pair moments appear here. -/
noncomputable def profileInput (P : Measure Ω) (X : Paths.Process Ω) (k ρ T : ℝ) : Prop :=
  ∀ l r : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → h ≤ T/2 → ∀ x ∈ Icc l r,
    Integrable (atZoom momentWeight X k h T x) P ∧
      (∫ w, atZoom momentWeight X k h T x w ∂P) ≤ M * h^ρ

noncomputable def halfInput (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FiniteMeasure ℝ → ℝ)
    (X : Paths.Process Ω) (k ρ T : ℝ) : Prop :=
  ∀ h x : ℝ, 0 < h → h ≤ T/2 →
    P[atZoom Φ X k (h/2) T x | F (T-h).toNNReal] =ᵐ[P]
      fun w => (1/2:ℝ)^ρ * atZoom Φ X k h T x w

/-- Only the upper half of the covariance estimate at a single fixed
ratio is required. All restart times and both physical centres are explicit. -/
noncomputable def covarianceInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω) (k T : ℝ) : Prop :=
  ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ h x y : ℝ, 0 < h → h ≤ T/2 → x ≠ y →
    let t := (T-h).toNNReal
    let f := atZoom Φ X k (h/2) T x
    let g := atZoom Φ X k (h/2) T y
    ∀ᵐ w ∂P, P[f*g | F t] w - P[f | F t] w * P[g | F t] w ≤
      A * Real.exp (-(c*|x-y|^2/h)) *
        (atZoom decorWeight X k h T x w + atZoom decorWeight X k h T y w)

noncomputable def pairMean (P : Measure Ω) (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (k ρ T x y h : ℝ) :=
  h^(-ρ) * h^(-ρ) * (∫ w, atZoom Φ X k h T x w * atZoom Φ X k h T y w ∂P)

theorem observationMeas (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (h k T x : ℝ) :
    Measurable (atZoom Φ X k h T x) :=
  zoomApply (Y := X (T-h).toNNReal) path.adapted.measurable mΦ _ _ _

theorem productProfile (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (wx : Integrable (atZoom momentWeight X k h T x) P)
    (wy : Integrable (atZoom momentWeight X k h T y) P) :
    Integrable (atZoom Φ X k h T x * atZoom Φ X k h T y) P ∧
    (∫ w, atZoom Φ X k h T x w * atZoom Φ X k h T y w ∂P) ≤
      (∫ w, atZoom momentWeight X k h T x w ∂P) +
      (∫ w, atZoom momentWeight X k h T y w ∂P) := by
  have p (w) : atZoom Φ X k h T x w * atZoom Φ X k h T y w ≤
      atZoom momentWeight X k h T x w + atZoom momentWeight X k h T y w := by
    unfold atZoom
    generalize zoomState (X (T-h).toNNReal w) h k x = a
    generalize zoomState (X (T-h).toNNReal w) h k y = b
    nlinarith [squareWeightLe dom a,squareWeightLe dom b,sq_nonneg (Φ a - Φ b)]
  have j := (wx.add wy).mono' (((observationMeas path mΦ h k T x).mul
    (observationMeas path mΦ h k T y)).aestronglyMeasurable) (ae_of_all _ fun w => by
      simp only [Pi.mul_apply,Pi.add_apply,atZoom]
      rw [Real.norm_of_nonneg (mul_nonneg (dom _).1 (dom _).1)]
      exact p w)
  rw [← integral_add wx wy]
  exact ⟨j,integral_mono j (wx.add wy) p⟩

theorem pairMeanPoint (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (hh : 0 < h)
    (wx : Integrable (atZoom momentWeight X k h T x) P ∧
      (∫ w, atZoom momentWeight X k h T x w ∂P) ≤ M * h^ρ)
    (wy : Integrable (atZoom momentWeight X k h T y) P ∧
      (∫ w, atZoom momentWeight X k h T y w ∂P) ≤ M * h^ρ) :
    pairMean P Φ X k ρ T x y h ≤ 2*M * h^(-ρ) := by
  have hp := Real.rpow_pos_of_pos hh ρ
  unfold pairMean
  refine (mul_le_mul_of_nonneg_left ((productProfile path mΦ dom wx.1 wy.1).2.trans
    (add_le_add wx.2 wy.2)) (by positivity : 0 ≤ h^(-ρ)*h^(-ρ))).trans_eq ?_
  rw [Real.rpow_neg hh.le]
  field_simp
  ring

variable [IsProbabilityMeasure P]

theorem rawCovStep {t : ℝ≥0} {f g v z L R : Ω → ℝ} {q J : ℝ}
    (ii : Integrable (v*z) P) (iL : Integrable L P) (iR : Integrable R P)
    (left : P[f | F t] =ᵐ[P] fun w => q*v w)
    (right : P[g | F t] =ᵐ[P] fun w => q*z w)
    (cov : ∀ᵐ w ∂P, P[f*g | F t] w - P[f | F t] w * P[g | F t] w ≤ J*(L w + R w)) :
    (∫ w, f w * g w ∂P) ≤ q*q*(∫ w, v w * z w ∂P) + J*((∫ w, L w ∂P) + ∫ w, R w ∂P) := by
  have b : P[f*g | F t] ≤ᵐ[P] (q*q) • (v*z) + J • (L+R) := by
    filter_upwards [left,right,cov] with w a b d
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    rw [a,b] at d
    linarith
  have e := integral_mono_ae integrable_condExp
    ((ii.smul (q*q)).add ((iL.add iR).smul J)) b
  rw [integral_condExp (F.le t),integral_add' (ii.smul _) ((iL.add iR).smul _)] at e
  simp only [Pi.smul_apply] at e
  rw [integral_smul,integral_smul,integral_add' iL iR] at e
  exact e

theorem halfNormalize (hh : 0 < h) (ρ : ℝ) : (h/2)^(-ρ) * (1/2:ℝ)^ρ = h^(-ρ) := by
  rw [rpowHalf hh,Real.div_rpow zero_le_one (by norm_num : (0:ℝ) ≤ 2),Real.one_rpow]
  have p := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) ρ
  field_simp

noncomputable def stepCost (A M ρ : ℝ) := (2:ℝ)^ρ * 2^ρ * (2*A*M)

theorem pairMeanStep (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (le : h ≤ T/2) (ha : 0 ≤ A)
    (wx : Integrable (atZoom momentWeight X k h T x) P ∧
      (∫ w, atZoom momentWeight X k h T x w ∂P) ≤ M * h^ρ)
    (wy : Integrable (atZoom momentWeight X k h T y) P ∧
      (∫ w, atZoom momentWeight X k h T y w ∂P) ≤ M * h^ρ)
    (half : halfInput P F Φ X k ρ T)
    (cov : let t := (T-h).toNNReal
           let f := atZoom Φ X k (h/2) T x
           let g := atZoom Φ X k (h/2) T y
           ∀ᵐ w ∂P, P[f*g | F t] w - P[f | F t] w * P[g | F t] w ≤
             A * Real.exp (-(c*|x-y|^2/h)) *
               (atZoom decorWeight X k h T x w + atZoom decorWeight X k h T y w)) :
    pairMean P Φ X k ρ T x y (h/2) ≤ pairMean P Φ X k ρ T x y h +
      stepCost A M ρ * h^(-ρ) * Real.exp (-(c*|x-y|^2/h)) := by
  let J := A * Real.exp (-(c*|x-y|^2/h))
  have j : 0 ≤ J := by unfold J; positivity
  have a := rawCovStep (J := J) (productProfile path mΦ dom wx.1 wy.1).1 wx.1 wy.1
    (half h x hh le) (half h y hh le) (by
      filter_upwards [cov] with w d
      exact d.trans (mul_le_mul_of_nonneg_left
        (add_le_add (decorWeightLe _) (decorWeightLe _)) j))
  have b := a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add wx.2 wy.2) j))
  refine (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ (h/2)^(-ρ)*(h/2)^(-ρ))).trans_eq ?_
  rw [mul_add,← mul_assoc, mul_mul_mul_comm ((h/2)^(-ρ)) _ _ _,halfNormalize hh]
  unfold pairMean J stepCost
  congr 1
  rw [rpowHalf hh,Real.rpow_neg hh.le]
  have p := Real.rpow_pos_of_pos hh ρ
  field_simp
  ring

omit [IsProbabilityMeasure P] in
theorem pairMeanToDensity (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (wx : Integrable (atZoom momentWeight X k h T x) P)
    (wy : Integrable (atZoom momentWeight X k h T y) P) (ρ : ℝ) :
    (∫⁻ w, boundaryDensity Φ X k ρ T h w x * boundaryDensity Φ X k ρ T h w y ∂P) =
      ENNReal.ofReal (pairMean P Φ X k ρ T x y h) := by
  have i := (productProfile path mΦ dom wx wy).1.const_mul (h^(-ρ)*h^(-ρ))
  simp only [Pi.mul_apply] at i
  unfold pairMean
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal i (ae_of_all P fun w =>
    mul_nonneg (by positivity) (mul_nonneg (dom _).1 (dom _).1))]
  refine lintegral_congr fun w => ?_
  unfold boundaryDensity
  have z : 0 ≤ h^(-ρ) * atZoom Φ X k h T x w := mul_nonneg (by positivity) (dom _).1
  rw [← ENNReal.ofReal_mul z,mul_mul_mul_comm]

theorem twoCentreFromCovariance (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1)
    (one : profileInput P X k ρ T) (half : halfInput P F Φ X k ρ T)
    (cov : covarianceInput P F Φ X k T) : twoCentreInput P Φ X k ρ T := by
  obtain ⟨A,c,ha,hc,cov⟩ := cov
  intro l r
  obtain ⟨M,hm,one⟩ := one l r
  have hb : 0 ≤ stepCost A M ρ := by unfold stepCost; positivity
  have h2 : 0 ≤ 2*M := by positivity
  have ht' : 0 < T/2 := by positivity
  refine ⟨pairFactor (2*M) (stepCost A M ρ) c ρ (T/2),pairFactorNonneg h2 hb hc hr ht',
    fun h hh le x hx y hy ne => ?_⟩
  rw [pairMeanToDensity path mΦ dom hh (one h hh le x hx).1 (one h hh le y hy).1]
  exact ENNReal.ofReal_le_ofReal (dyadicPairBound (U := pairMean P Φ X k ρ T x y)
    h2 hb hc hp hr ht'
    (fun s hs u => pairMeanPoint path mΦ dom hs (one s hs u x hx) (one s hs u y hy))
    (fun s hs u => pairMeanStep path mΦ dom hs u ha (one s hs u x hx) (one s hs u y hy)
      half (cov s x y hs u ne)) hh le)

end CriticalGeometry
