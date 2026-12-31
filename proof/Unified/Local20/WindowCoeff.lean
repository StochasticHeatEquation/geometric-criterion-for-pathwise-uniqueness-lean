import Unified.Local20.WindowDriver

/-! Truncated secant and residual in the physical geometry.
The two scalar secant lemmas follow CriticalBridge.lean at 24c8b2aa. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window

theorem residualOrdered {x y b γ : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hb : 0 < b) (hg : 0 < γ) (hg' : γ < 1) :
    0 ≤ slope γ b x y ∧ slope γ b x y ≤ b ∧
    |x^γ - y^γ - slope γ b x y * (x-y)| ≤
      (if 0 < x ∧ x ≤ b^(-1/(1-γ)) then (x-y)^γ else 0) := by
  have hx := hy.trans_lt hxy
  have hd := sub_pos.mpr hxy
  have hs : 0 ≤ (x^γ-y^γ)/(x-y) :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hxy.le hg.le)) hd.le
  have le : slope γ b x y ≤ (x^γ-y^γ)/(x-y) := min_le_right _ _
  have nn : 0 ≤ slope γ b x y := le_min hb.le hs
  refine ⟨nn,min_le_left _ _,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd).mp le))]
  split
  · have h := Real.rpow_add_le_add_rpow hd.le hy hg.le hg'.le
    rw [sub_add_cancel] at h
    linarith [mul_nonneg nn hd.le]
  next h =>
    have above : b^(-1/(1-γ)) ≤ x := le_of_not_ge fun h' => h ⟨hx,h'⟩
    have sx : x^(γ-1) ≤ b := by
      have k := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hb _) above
        (sub_nonpos.mpr hg'.le)
      rw [← Real.rpow_mul hb.le, show -1/(1-γ)*(γ-1) = 1 by
        rw [div_mul_eq_mul_div,div_eq_iff (by linarith : 1-γ ≠ 0)]; ring,
        Real.rpow_one] at k
      exact k
    have sy : y*x^(γ-1) ≤ y^γ := by
      rcases hy.eq_or_lt with rfl|p
      · simp [Real.zero_rpow hg.ne']
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos p hxy.le (sub_nonpos.mpr hg'.le)) hy).trans_eq ?_
      rw [Real.rpow_sub_one p.ne',mul_div_cancel₀ _ p.ne']
    have sx' : x*x^(γ-1) = x^γ := by
      rw [Real.rpow_sub_one hx.ne',mul_div_cancel₀ _ hx.ne']
    have cap : (x^γ-y^γ)/(x-y) ≤ b :=
      (div_le_iff₀ hd).mpr (by linarith [mul_le_mul_of_nonneg_right sx hd.le])
    rw [slope,min_eq_right cap,div_mul_cancel₀ _ hd.ne',sub_self]

theorem truncatedResidual {x y b γ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 < b) (hg : 0 < γ) (hg' : γ < 1) :
    0 ≤ slope γ b x y ∧ slope γ b x y ≤ b ∧
    |x^γ - y^γ - slope γ b x y * (x-y)| ≤
      (if 0 < max x y ∧ max x y ≤ b^(-1/(1-γ)) then |x-y|^γ else 0) := by
  rcases lt_trichotomy y x with h|rfl|h
  · rw [max_eq_left h.le,abs_of_pos (sub_pos.mpr h)]
    exact residualOrdered hy h hb hg hg'
  · simp [slope,hb.le,Real.zero_rpow hg.ne']
  have eq : slope γ b x y = slope γ b y x := by
    unfold slope
    rw [← neg_sub (y^γ), ← neg_sub y, neg_div_neg_eq]
  rw [eq, max_eq_right h.le,abs_sub_comm x y,abs_of_pos (sub_pos.mpr h),
    show x^γ-y^γ-slope γ b y x*(x-y) =
      -(y^γ-x^γ-slope γ b y x*(y-x)) by ring,abs_neg]
  exact residualOrdered hx h hb hg hg'



variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
variable {U V : Ω → Field} {γ B : ℝ}

theorem zoom_meas (pu : Paths.PredictableField F.predictable u)
    (h : ℝ≥0) (k : ℝ) (τ : Ω → ℝ≥0) (x : ℝ) (ω : Ω) :
    Measurable (zoom u h k τ x ω) := by
  have hp : Tail.Pred F (fun t w y => (u t w y : ℝ)) :=
    NNReal.continuous_coe.measurable.comp pu
  have hm : Measurable (val u ω) := hp.meas.comp (measurable_const (a := ω) |>.prodMk measurable_id)
  exact measurable_const.mul (hm.comp
    (show Measurable (coord h (τ ω) x) by unfold coord; fun_prop))

omit m in
theorem zoom_nn (u : Paths.Field Ω) (hh : 0 < h) (k : ℝ) (τ : Ω → ℝ≥0)
    (x : ℝ) (ω : Ω) (p : Plane) : 0 ≤ zoom u h k τ x ω p :=
  mul_nonneg (Real.rpow_pos_of_pos (show (0:ℝ) < h from hh) _).le (NNReal.coe_nonneg _)

theorem coeff_pred (p : Tail.Pred F (readField U)) (q : Tail.Pred F (readField V)) (γ B : ℝ) :
    Tail.Pred F (readField (coeff γ B U V)) := by
  unfold Tail.Pred at *
  exact measurable_const.min (((p.pow_const γ).sub (q.pow_const γ)).div (p.sub q))

def powerDiff (γ : ℝ) (U V : Ω → Field) (ω : Ω) (p : Plane) := U ω p ^ γ - V ω p ^ γ

theorem power_pred (p : Tail.Pred F (readField U)) (q : Tail.Pred F (readField V)) (γ : ℝ) :
    Tail.Pred F (readField (powerDiff γ U V)) := by
  unfold Tail.Pred at *
  exact (p.pow_const γ).sub (q.pow_const γ)

omit m in
theorem forcing_eq (γ B : ℝ) (U V : Ω → Field) :
    forcing (coeff γ B U V) (U-V) (rem γ B U V) = powerDiff γ U V := by
  funext ω p
  simp [forcing,rem,powerDiff]

theorem coeff_bound (hu : ∀ ω, Measurable (U ω)) (hv : ∀ ω, Measurable (V ω))
    (nu : ∀ ω p, 0 ≤ U ω p) (nv : ∀ ω p, 0 ≤ V ω p)
    (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < B) {L : ℝ} (hL : B ≤ L) :
    Coefficient P L (coeff γ B U V) := by
  refine ⟨ae_of_all _ fun ω => ?_,ae_of_all _ fun ω => ae_of_all _ fun p => ?_⟩
  · exact measurable_const.min ((((hu ω).pow_const γ).sub ((hv ω).pow_const γ)).div
      ((hu ω).sub (hv ω)))
  · have h := truncatedResidual (nu ω p) (nv ω p) hb hg hg'
    exact ⟨h.1,h.2.1.trans hL⟩

omit m in
theorem rem_bound (nu : ∀ ω p, 0 ≤ U ω p) (nv : ∀ ω p, 0 ≤ V ω p)
    (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < B) (ω : Ω) (p : Plane) :
    ‖rem γ B U V ω p‖ ≤ (B ^ (-1/(1-γ))) ^ γ := by
  rw [Real.norm_eq_abs]
  refine (truncatedResidual (nu ω p) (nv ω p) hb hg hg').2.2.trans ?_
  split
  next h =>
    apply Real.rpow_le_rpow (abs_nonneg _) _ hg.le
    exact (abs_sub_le_iff.mpr ⟨(sub_le_self _ (nv ω p)).trans (le_max_left _ _),
      (sub_le_self _ (nu ω p)).trans (le_max_right _ _)⟩).trans h.2
  · positivity

end Unified.Local20.Window

#check Unified.Local20.Window.coeff_bound
#print axioms Unified.Local20.Window.zoom_meas
#print axioms Unified.Local20.Window.coeff_pred
#print axioms Unified.Local20.Window.rem_bound
