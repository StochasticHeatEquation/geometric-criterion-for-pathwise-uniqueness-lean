import Unified.LinearInputs16.DirichletModeExt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16

def cosMode (a b : ℝ) (j : ℤ) (y : ℝ) : ℝ := Real.cos ((j:ℝ)*Real.pi/(b-a)*(y-a))

theorem cosMode_continuous (a b : ℝ) (j : ℤ) : Continuous (cosMode a b j) := by unfold cosMode; fun_prop

theorem cosMode_integral {a b : ℝ} (hab : a < b) (j : ℤ) :
    (∫ y in Ioo a b, cosMode a b j y) = if j = 0 then b-a else 0 := by
  classical
  by_cases hj : j = 0
  · subst j
    simp only [cosMode,Int.cast_zero,zero_mul,zero_div,Real.cos_zero,if_pos rfl,integral_const,
      Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),smul_eq_mul,mul_one,if_true]
  · rw [if_neg hj,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab.le]
    let c := (j:ℝ)*Real.pi/(b-a)
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hj) Real.pi_ne_zero) (sub_ne_zero.mpr hab.ne')
    have hd (y : ℝ) : HasDerivAt (fun y => Real.sin (c*(y-a))/c) (cosMode a b j y) y := by
      have h := (((hasDerivAt_id y).sub_const a).const_mul c).sin.div_const c
      convert h using 1 <;> simp only [id_eq,mul_one]
      unfold cosMode c
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) ((cosMode_continuous a b j).intervalIntegrable a b)]
    have he : c*(b-a) = (j:ℝ)*Real.pi := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    rw [he,Real.sin_int_mul_pi,sub_self,mul_zero,Real.sin_zero,zero_div,sub_zero]

theorem dirichletMode_continuous (a b : ℝ) (n : ℕ) : Continuous (dirichletMode a b n) := by
  unfold dirichletMode
  fun_prop

theorem dirichletMode_orthogonal {a b : ℝ} (hab : a < b) (m n : ℕ) :
    (∫ y in Ioo a b, dirichletMode a b m y * dirichletMode a b n y) =
      if m = n then (b-a)/2 else 0 := by
  classical
  have he (y : ℝ) : dirichletMode a b m y * dirichletMode a b n y =
      (cosMode a b ((m:ℤ)-(n:ℤ)) y - cosMode a b ((m:ℤ)+(n:ℤ)+2) y)/2 := by
    unfold dirichletMode cosMode dirichletFreq
    have hh1 : (((m:ℤ)-(n:ℤ):ℤ):ℝ)*Real.pi/(b-a)*(y-a) =
        ((m+1:ℕ)*Real.pi/(b-a)*(y-a) - (n+1:ℕ)*Real.pi/(b-a)*(y-a)) := by
      push_cast
      ring
    have hh2 : (((m:ℤ)+(n:ℤ)+2:ℤ):ℝ)*Real.pi/(b-a)*(y-a) =
        ((m+1:ℕ)*Real.pi/(b-a)*(y-a) + (n+1:ℕ)*Real.pi/(b-a)*(y-a)) := by
      push_cast
      ring
    rw [hh1,hh2,Real.cos_sub,Real.cos_add]
    ring
  simp only [he,integral_div]
  have hInt (i : ℤ) : IntegrableOn (cosMode a b i) (Ioo a b) :=
    ((cosMode_continuous a b i).intervalIntegrable a b).1.mono_set Ioo_subset_Ioc_self
  rw [integral_sub (hInt _) (hInt _),cosMode_integral hab,cosMode_integral hab]
  have hp : (m:ℤ)+(n:ℤ)+2 ≠ 0 := by omega
  rw [if_neg hp]
  by_cases hmn : m = n
  · subst n; simp
  · have hd : (m:ℤ)-(n:ℤ) ≠ 0 := by omega
    rw [if_neg hd,if_neg hmn]
    norm_num

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.dirichletMode_orthogonal
