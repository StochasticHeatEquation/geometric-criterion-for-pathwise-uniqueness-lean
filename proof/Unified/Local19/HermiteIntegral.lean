import Unified.Local19.Hermite
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integration of the pointwise Hermite bound. Only scalar polynomial
moments are needed in addition to the location and separation of nodes. -/

noncomputable section
open Finset Polynomial MeasureTheory
open Set (Icc Ioc Ioo)

namespace Unified.Local19

def nodalMass (u : Fin 19 → ℝ) (a h : ℝ) : ℝ :=
  ∫ s in Ioc a (a+h), ((Lagrange.nodal univ u).eval s)^2

theorem hermite_integral {a h b A : ℝ} {f : ℝ → ℝ} {u : Fin 19 → ℝ} {w : Fin 19 → ℝ}
    (hu : Function.Injective u) (hI : ∀ i, u i ∈ Ioo a (a+h))
    (he : ∀ P : ℝ[X], P.natDegree < 38 →
      (∫ s in Ioc a (a+h), P.eval s) = ∑ i, w i * P.eval (u i))
    (hb : 0 < b) (ha : 0 ≤ A) (hf : DiscBound (Icc a (a+h)) f b A) :
    |(∫ s in Ioc a (a+h), f s) - ∑ i, w i * f (u i)| ≤ A / b ^ 38 * nodalMass u a h := by
  obtain ⟨P, hdeg, hp, hp'⟩ := hermite_fit hu f
  let Q := Lagrange.nodal univ u
  have hi : IntegrableOn f (Ioc a (a+h)) :=
    (hf.continuousOn hb).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hj : IntegrableOn (fun s => P.eval s) (Ioc a (a+h)) :=
    P.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hk : IntegrableOn (fun s => A / b ^ 38 * (Q.eval s)^2) (Ioc a (a+h)) :=
    (continuousOn_const.mul (Q.continuousOn.pow 2)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have eq := he P hdeg
  simp_rw [hp] at eq
  rw [← eq, ← integral_sub hi hj, ← Real.norm_eq_abs, nodalMass, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hk
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact hermite_remainder hu hI hb ha hf hdeg hp hp' (Set.Ioc_subset_Icc_self hs)

theorem hermite_gauss {a h b A : ℝ} {f : ℝ → ℝ} {u : Fin 19 → ℝ} {w : Fin 19 → ℝ}
    (hu : Function.Injective u) (hI : ∀ i, u i ∈ Ioo a (a+h))
    (he : ∀ P : ℝ[X], P.natDegree < 38 →
      (∫ s in Ioc a (a+h), P.eval s) = ∑ i, w i * P.eval (u i))
    (hm : nodalMass u a h ≤ 2*h*(h/4)^38)
    (hb : 0 < b) (ha : 0 ≤ A) (hf : DiscBound (Icc a (a+h)) f b A) :
    |(∫ s in Ioc a (a+h), f s) - ∑ i, w i * f (u i)| ≤ 2*A*h*(h/(4*b))^38 := by
  refine (hermite_integral hu hI he hb ha hf).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A / b ^ 38)).trans_eq ?_)
  rw [div_pow, div_pow, mul_pow]
  ring

end Unified.Local19
