import Unified.Local17.PeriodAverage

/-!
The log-period orbit from spectral-proof.tex (25b7dffd), review 30.
Composition and finite integrability are required just for the orbit of F.
The integrated kernel on [0,∞) is measurable jointly with the starting state.
This statement does not infer strict positivity on boxes from an average.
-/

open MeasureTheory ProbabilityTheory Set Function

noncomputable section
namespace Unified.Local17

variable {E : Type*} [MeasurableSpace E] {Q : ℝ → Kernel E E}
    {V F : E → ℝ} {C ρ b : ℝ}

def zoomOrbit (Q : ℝ → Kernel E E) (F : E → ℝ) (ρ t : ℝ) (x : E) :=
  Real.exp (ρ*t) * act (Q (Real.exp (-max t 0))) F x

private theorem zoomOrbit_posTime {t : ℝ} (ht : 0 ≤ t) (x : E) :
    zoomOrbit Q F ρ t x = Real.exp (ρ*t) * act (Q (Real.exp (-t))) F x := by
  rw [zoomOrbit, max_eq_left ht]

private theorem scale_mem {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ∈ Ioc (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

theorem zoom_period_averaging
    (hb : b ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ C)
    (hF : ∀ x, 0 ≤ F x)
    (sub : ∀ c ∈ Ioc (0 : ℝ) 1, ∀ x, Q c x univ ≤ 1)
    (joint : Measurable (fun p : ℝ × E =>
      act (Q (Real.exp (-max p.1 0))) F p.2))
    (comp : ∀ c ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x,
      Integrable (act (Q s) F) (Q c x) ∧ act (Q c) (act (Q s) F) x = act (Q (c*s)) F x)
    (eig : ∀ x, act (Q b) F x = b ^ ρ * F x)
    (bound : ∀ s ∈ Icc b 1, ∀ x, act (Q s) F x ≤ C * V x) :
    let A := average (-Real.log b) (zoomOrbit Q F ρ)
    Measurable A ∧ (∃ D : ℝ, 0 ≤ D ∧ ∀ x, 0 ≤ A x ∧ A x ≤ D * V x) ∧
      ∀ c ∈ Ioc (0 : ℝ) 1, ∀ x, act (Q c) A x = c ^ ρ * A x := by
  let T := -Real.log b
  have ht : 0 < T := neg_pos.mpr (Real.log_neg hb.1 hb.2)
  have bi : b ∈ Ioc (0 : ℝ) 1 := ⟨hb.1, hb.2.le⟩
  let G := zoomOrbit Q F ρ
  have mg : Measurable (uncurry G) :=
    (measurable_const.mul measurable_fst).exp.mul joint
  have nn (t : ℝ) (_ : 0 ≤ t) (x : E) : 0 ≤ G t x :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg hF)
  let D := Real.exp (|ρ| * T) * C
  have bd (x) (t : ℝ) (h : t ∈ Icc (0 : ℝ) T) : G t x ≤ D * V x := by
    have s : b ≤ Real.exp (-t) := by
      have e : Real.log b ≤ -t := by have := h.2; unfold T at this; linarith
      exact (Real.exp_log hb.1).symm.le.trans (Real.exp_le_exp.mpr e)
    have e : ρ*t ≤ |ρ| * T :=
      (mul_le_mul_of_nonneg_right (le_abs_self ρ) h.1).trans
        (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
    unfold G D
    rw [zoomOrbit_posTime h.1, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr e) (bound _ ⟨s, (scale_mem h.1).2⟩ x)
      (integral_nonneg hF) (Real.exp_pos _).le
  have per (x) (t : ℝ) (p : 0 ≤ t) : G (t+T) x = G t x := by
    have e : Real.exp (-(t+T)) = Real.exp (-t) * b := by
      unfold T
      rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hb.1]
    have d : Real.exp (ρ * (t+T)) * b ^ ρ = Real.exp (ρ*t) := by
      rw [Real.rpow_def_of_pos hb.1, ← Real.exp_add]
      unfold T
      congr 1
      ring
    unfold G
    rw [zoomOrbit_posTime (add_nonneg p ht.le), zoomOrbit_posTime p, e,
      ← (comp _ (scale_mem p) b bi x).2, show act (Q b) F = fun y => b ^ ρ * F y from funext eig]
    unfold act
    rw [integral_const_mul, ← mul_assoc, d]
  refine ⟨average_measurable mg, ⟨D, mul_nonneg (Real.exp_pos _).le hc,
    fun x => average_bounds ht mg x (fun t h => ⟨nn t h.1 x, bd x t h⟩)⟩, ?_⟩
  intro c ci x
  let _ : IsFiniteMeasure (Q c x) := ⟨(sub c ci x).trans_lt ENNReal.one_lt_top⟩
  have w := neg_nonneg.mpr (Real.log_nonpos ci.1.le ci.2)
  refine average_eigen ht w (Real.rpow_nonneg ci.1.le ρ) mg nn x (per x) (bd x) ?_ ?_
  · intro t p
    have e : G t = fun y => Real.exp (ρ*t) * act (Q (Real.exp (-t))) F y :=
      funext (zoomOrbit_posTime p)
    rw [e]
    exact (comp c ci _ (scale_mem p) x).1.const_mul _
  · intro t p
    have e : G t = fun y => Real.exp (ρ*t) * act (Q (Real.exp (-t))) F y :=
      funext (zoomOrbit_posTime p)
    have s : Real.exp (-(t + -Real.log c)) = c * Real.exp (-t) := by
      rw [neg_add, neg_neg, Real.exp_add, Real.exp_log ci.1, mul_comm]
    have d : c ^ ρ * Real.exp (ρ * (t + -Real.log c)) = Real.exp (ρ*t) := by
      rw [Real.rpow_def_of_pos ci.1, ← Real.exp_add]
      congr 1
      ring
    have a : act (Q c) (G t) x =
        Real.exp (ρ*t) * act (Q c) (act (Q (Real.exp (-t))) F) x := by
      rw [e, act, integral_const_mul]
      rfl
    rw [a, (comp c ci _ (scale_mem p) x).2]
    unfold G
    rw [zoomOrbit_posTime (add_nonneg p w), s, ← mul_assoc, d]

end Unified.Local17
