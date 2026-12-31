import Unified.Theory05.LevyProjection
import Mathlib.Tactic.Linarith

noncomputable section
namespace Theory05.Levy
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ}

/-- No normalization by the probability of the conditioning event. -/
theorem gaussian_map {Y : Ω → ℝ} (hy : Measurable Y) {A : Set Ω} (v : ℝ≥0)
    (h : ∀ u : ℝ, (∫ ω in A, phase (u * Y ω) ∂P) =
      (P.real A : ℂ) * normal (u^2 * (v:ℝ))) :
    (P.restrict A).map Y = P A • gaussianReal 0 v := by
  have := Measure.smul_finite (gaussianReal 0 v) (measure_ne_top P A)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply_real,integral_map hy.aemeasurable (by fun_prop),
    charFun_apply_real, integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal,
    Complex.real_smul]
  have he := h u
  simp only [phase,Complex.ofReal_mul,Measure.real,normal,Complex.ofReal_pow] at he
  rw [he]
  congr 2
  push_cast
  ring

variable {M : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → ℝ}

/-- Positivity follows already from the projected true martingale,
even without a separate matrix positivity assumption. -/
theorem variance_nonneg (h : Joint M C F P) (c : Fin d → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    0 ≤ variance C c s t := by
  have he := joint_event h c hst (A := univ) MeasurableSet.univ
  simp only [setIntegral_univ,probReal_univ,Complex.ofReal_one,one_mul] at he
  have hb := norm_integral_le_integral_norm (μ := P) (fun ω => phase (increment M c s t ω))
  rw [he] at hb
  simp [normal,Complex.norm_exp,norm_phase,Real.exp_le_one_iff] at hb
  linarith

omit m in
theorem scale_increment (M : Fin d → ℝ≥0 → Ω → ℝ) (c : Fin d → ℝ)
    (s t : ℝ≥0) (ω : Ω) (u : ℝ) :
    increment M (fun i => u * c i) s t ω = u * increment M c s t ω := by
  simp only [increment,Finset.mul_sum,mul_assoc]

theorem scale_variance (C : Fin d → Fin d → ℝ≥0 → ℝ) (c : Fin d → ℝ)
    (s t : ℝ≥0) (u : ℝ) :
    variance C (fun i => u * c i) s t = u^2 * variance C c s t := by
  simp only [variance,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem increment_meas (had : ∀ i, Adapted F (M i)) (c : Fin d → ℝ) (s t : ℝ≥0) :
    Measurable (increment M c s t) :=
  Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul
    (((had i t).mono (F.le t) le_rfl).sub ((had i s).mono (F.le s) le_rfl)))

theorem joint_gaussian (h : Joint M C F P) (had : ∀ i, Adapted F (M i)) (c : Fin d → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    (P.restrict A).map (increment M c s t) =
      P A • gaussianReal 0 ⟨variance C c s t,variance_nonneg h c hst⟩ := by
  apply gaussian_map (increment_meas had c s t)
  intro u
  simpa only [scale_increment,scale_variance] using! joint_event h (fun i => u*c i) hst ha

theorem joint_path_gaussian (h : Joint M C F P) (had : ∀ i, Adapted F (M i))
    (c : ℕ → Fin d → ℝ) {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ)
    {A : Set Ω} (ha : MeasurableSet[F (t 0)] A) :
    ∃ v : ℝ≥0, (v : ℝ) = pathVar C c t n ∧
      (P.restrict A).map (pathSum M c t n) = P A • gaussianReal 0 v := by
  have hp : 0 ≤ pathVar C c t n :=
    Finset.sum_nonneg fun k _ => variance_nonneg h (c k) (ht (Nat.le_succ k))
  refine ⟨⟨_,hp⟩,rfl,gaussian_map
    (Finset.measurable_fun_sum _ (fun k _ => increment_meas had (c k) _ _)) _ ?_⟩
  intro u
  simpa only [pathSum,pathVar,scale_increment,scale_variance,← Finset.mul_sum] using!
    joint_path_event h (fun k i => u*c k i) ht n ha

#print axioms joint_path_gaussian
end Theory05.Levy
