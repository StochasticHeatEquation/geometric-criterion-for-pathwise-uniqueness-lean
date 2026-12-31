import Unified.Theory08.Tests
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory08

def primitive (B : ℝ → ℝ) : Test := fun z _ => ∫ y in (0 : ℝ)..z, B y

variable {B : ℝ → ℝ} {z : ℝ} {n : Measure ℝ}

theorem primitive_hasDeriv (hz : 0 < z)
    (hi : ∀ y : ℝ, 0 < y → IntervalIntegrable B volume 0 y)
    (hc : ContinuousOn B (Ioi 0)) (n : Measure ℝ) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (relative (primitive B) z n t) (B (z*(1+x))) x := by
  have hp : 0 < z*(1+x) := by positivity
  have hm : StronglyMeasurableAtFilter B (𝓝 (z*(1+x))) :=
    ⟨Ioi 0, Ioi_mem_nhds hp, hc.aestronglyMeasurable measurableSet_Ioi⟩
  have d := intervalIntegral.integral_hasDerivAt_right (hi _ hp) hm
    (hc.continuousAt (Ioi_mem_nhds hp))
  have dh := ((hasDerivAt_id' x).const_add 1).const_mul z
  unfold relative primitive
  simpa [Function.comp_def, hz.ne'] using (d.comp x dh).div_const z

theorem primitive_first (hz : 0 < z)
    (hi : ∀ y : ℝ, 0 < y → IntervalIntegrable B volume 0 y)
    (hc : ContinuousOn B (Ioi 0)) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    rightD (relative (primitive B) z n t) x = B (z*(1+x)) := by
  exact (primitive_hasDeriv hz hi hc n t hx).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 x hx)

theorem primitive_gaussian (μ : Measure ℝ) (hz : 0 < z)
    (hi : ∀ y : ℝ, 0 < y → IntervalIntegrable B volume 0 y)
    (hc : ContinuousOn B (Ioi 0)) (hd : DifferentiableAt ℝ B z) :
    gaussian μ (primitive B) z n = μ.real univ * delta B z := by
  have he (t : ℝ) : rightD (rightD (relative (primitive B) z n t)) 0 = delta B z := by
    have dh : HasDerivAt (fun x : ℝ => z*(1+x)) z 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul z
    have d : HasDerivAt (fun x : ℝ => B (z*(1+x))) (deriv B z * z) 0 :=
      hd.hasDerivAt.comp_of_eq 0 dh (by simp)
    have du := (d.hasDerivWithinAt (s := Ici 0)).congr_of_mem
      (f₁ := rightD (relative (primitive B) z n t))
      (fun x hx => primitive_first hz hi hc t hx) self_mem_Ici
    rw [rightD, du.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici), delta, mul_comm]
  unfold gaussian
  simp_rw [he]
  rw [integral_const, smul_eq_mul]

end Unified.Theory08
