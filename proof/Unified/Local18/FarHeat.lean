import Unified.Local18.Barrier

/-! Translate the smaller interval towards the observation point.
The following comparisons use the actual Gaussian kernel at each
positive remaining lag, uniformly on the full dyadic step. -/
noncomputable section
open MeasureTheory Set SheTheorem

namespace Unified.Local18

def heatWindow (a b R : ℝ) (n : ℕ) :=
  Ioo (a - 4*R*Real.sqrt (stepTime n)) (b + 4*R*Real.sqrt (stepTime n))

def nearWindow (a b R : ℝ) (n : ℕ) :=
  Ioo (a - 4*R*Real.sqrt (stepTime (n+1)) - R*Real.sqrt (stepTime n)/2)
    (b + 4*R*Real.sqrt (stepTime (n+1)) + R*Real.sqrt (stepTime n)/2)

def windowHeat (A : Set ℝ) (t y : ℝ) := ∫ x in A, heatKernel t (y-x)

theorem shift_discount {t r R y x s : ℝ} (ht : 0 < t) (hr : t ≤ r)
    (hs : s^2 = R^2 * r / 16) (hy : s^2 ≤ s*(y-x)) :
    heatKernel t (y-x) ≤ Real.exp (-(R^2)/32) * heatKernel t (y-(s+x)) := by
  have he : -((y-x)^2)/(2*t) ≤ -(R^2)/32 + -((y-(s+x))^2)/(2*t) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*t)).mpr
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith only [hs,hy,mul_le_mul_of_nonneg_left hr (sq_nonneg R)]
  rw [heatKernel, ite_eq_left ht, heatKernel, ite_eq_left ht, mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

theorem window_translation {A B : Set ℝ} {t y s u : ℝ}
    (ma : MeasurableSet A) (mb : MeasurableSet B) (ht : 0 < t) (hu : 0 ≤ u)
    (inside : ∀ x ∈ A, s+x ∈ B)
    (compare : ∀ x ∈ A, heatKernel t (y-x) ≤ u * heatKernel t (y-(s+x))) :
    windowHeat A t y ≤ u * windowHeat B t y := by
  let g := fun x => heatKernel t (y-x)
  let shift := fun x : ℝ => s+x
  have mp : MeasurePreserving shift volume volume := measurePreserving_add_left _ _
  have emb : MeasurableEmbedding shift := (Homeomorph.addLeft s).measurableEmbedding
  have ig : Integrable g := integrable_heatKernel_sub ht y
  change (∫ x in A, g x) ≤ u * ∫ x in B, g x
  rw [← integral_indicator ma, ← integral_indicator mb,
    ← mp.integral_comp emb (B.indicator g), ← integral_const_mul]
  apply integral_mono (ig.indicator ma)
    ((mp.integrable_comp_of_integrable (ig.indicator mb)).const_mul u)
  intro x
  change A.indicator g x ≤ u * B.indicator g (shift x)
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem (show shift x ∈ B from inside x hx)]
    exact compare x hx
  rw [indicator_of_notMem hx]
  exact mul_nonneg hu (indicator_nonneg (fun z _ => heatKernel_nonneg t (y-z)) _)

theorem dyadic_sqrt (n : ℕ) :
    Real.sqrt (stepTime (n+1)) ≤ 3/4 * Real.sqrt (stepTime n) := by
  have h : stepTime (n+1) = stepTime n / 2 := by rw [stepTime, stepTime, pow_succ, div_eq_mul_inv]
  have p := stepTime_pos n
  have u := Real.sq_sqrt p.le
  have v := Real.sq_sqrt (stepTime_pos (n+1)).le
  apply (sq_le_sq₀ (Real.sqrt_nonneg (stepTime (n+1)))
    (by positivity : 0 ≤ 3/4 * Real.sqrt (stepTime n))).mp
  linarith only [p,h,u,v]

theorem far_window {a b R t y : ℝ} {n : ℕ}
    (hp : 0 < R) (ht : 0 < t) (hr : t ≤ stepTime n) (hy : y ∉ nearWindow a b R n) :
    windowHeat (heatWindow a b R (n+1)) t y ≤
      Real.exp (-(R^2)/32) * windowHeat (heatWindow a b R n) t y := by
  let δ := R * Real.sqrt (stepTime n) / 4
  have pd : 0 < δ := by unfold δ; have := stepTime_pos n; positivity
  have pos : 0 < R * Real.sqrt (stepTime n) := mul_pos hp (Real.sqrt_pos.mpr (stepTime_pos n))
  have sq : δ^2 = R^2 * stepTime n / 16 := by
    unfold δ
    rw [div_pow, mul_pow, Real.sq_sqrt (stepTime_pos n).le]
    ring
  have fit (s : ℝ) (hs : |s| ≤ δ) : ∀ x ∈ heatWindow a b R (n+1), s+x ∈ heatWindow a b R n := by
    intro x hx
    obtain ⟨l,u⟩ := abs_le.mp hs
    unfold δ at l u
    have e := mul_le_mul_of_nonneg_left (dyadic_sqrt n) hp.le
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rcases le_or_gt y (a-4*R*Real.sqrt (stepTime (n+1))-R*Real.sqrt (stepTime n)/2) with lo | lo
  · refine window_translation measurableSet_Ioo measurableSet_Ioo ht (Real.exp_pos _).le
      (fit (-δ) (by rw [abs_neg,abs_of_pos pd])) ?_
    intro x hx
    apply shift_discount (s := -δ) (R := R) ht hr (by rw [neg_sq, sq])
    have h : δ ≤ x-y := by unfold δ; linarith [hx.1]
    linarith only [mul_le_mul_of_nonneg_left h pd.le]
  have hi : b+4*R*Real.sqrt (stepTime (n+1))+R*Real.sqrt (stepTime n)/2 ≤ y :=
    le_of_not_gt fun h => hy ⟨lo,h⟩
  refine window_translation measurableSet_Ioo measurableSet_Ioo ht (Real.exp_pos _).le
    (fit δ (abs_of_pos pd).le) ?_
  intro x hx
  apply shift_discount ht hr sq
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by unfold δ; linarith [hx.2]) pd.le

theorem far_radius (d : ℝ) : ∃ R : ℝ, 4 ≤ R ∧ Real.exp (-(R^2)/32) ≤ smallFee d := by
  have u := smallFee_pos d
  let R := max 4 (Real.sqrt (32 * (smallFee d)⁻¹))
  have h : 32 * (smallFee d)⁻¹ ≤ R^2 :=
    (Real.sqrt_le_iff.mp (show Real.sqrt (32 * (smallFee d)⁻¹) ≤ R from le_max_right _ _)).2
  refine ⟨R,le_max_left _ _,?_⟩
  rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) u]
  linarith [Real.add_one_le_exp (R^2/32)]

def farMean (a b R : ℝ) (n : ℕ) (V : Measure (ℝ × ℝ)) :=
  ∫ z, windowHeat (heatWindow a b R (n+1)) z.1 z.2 ∂V

/-- V is used on the pre-crossing far region, indexed by the
remaining lag and the spatial variable. -/
theorem far_accumulated {a b R d m : ℝ} {n : ℕ} {V : Measure (ℝ × ℝ)}
    (hr : 0 < R) (wide : Real.exp (-(R^2)/32) ≤ smallFee d)
    (supp : ∀ᵐ z ∂V, 0 < z.1 ∧ z.1 ≤ stepTime n ∧ z.2 ∉ nearWindow a b R n)
    (hi : Integrable (fun z => windowHeat (heatWindow a b R n) z.1 z.2) V)
    (mean : (∫ z, windowHeat (heatWindow a b R n) z.1 z.2 ∂V) ≤ stepTime n * m) :
    farMean a b R n V ≤ smallFee d * (stepTime n * m) := by
  have nonneg (A : Set ℝ) (t y : ℝ) : 0 ≤ windowHeat A t y :=
    integral_nonneg fun _ => heatKernel_nonneg _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mean (smallFee_pos d).le)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all V fun z => nonneg (heatWindow a b R (n+1)) z.1 z.2) (hi.const_mul _) ?_
  filter_upwards [supp] with z hz
  exact (far_window hr hz.1 hz.2.1 hz.2.2).trans
    (mul_le_mul_of_nonneg_right wide (nonneg _ _ _))

end Unified.Local18
