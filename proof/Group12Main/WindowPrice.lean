import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace SHEUnified.Group12.Slice

variable {ε η A t : ℝ}

lemma shrink (c : ℝ) (he : 0 < ε) : ∃ d : ℝ, 0 < d ∧ c*d ≤ ε := by
  refine ⟨ε/(|c|+1),by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
    (by positivity : 0 ≤ ε/(|c|+1))).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem price_window (A t : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ 2*A * ((1+t^2+t^2) ^ (1/2:ℝ) * d ^ (1/8:ℝ)) ≤ ε := by
  have h : Tendsto (fun d : ℝ => 2*A*((1+t^2+t^2)^(1/2:ℝ)*d^(1/8:ℝ)))
      (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1/8:ℝ) ≠ 0)] using
      (((tendsto_id (x := 𝓝 (0:ℝ))).rpow_const (p := 1/8) (.inr (by norm_num))).const_mul
        ((1+t^2+t^2)^(1/2:ℝ))).const_mul (2*A)
  exact ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((h.eventually (ge_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists

lemma price_interval (A B R : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      A * (2 * (B * (2 * (3*η * volume.real (Icc (-R) R))))) ≤ ε := by
  obtain ⟨d,p,b⟩ := shrink (A*2*B*2*3*volume.real (Icc (-R) R)) he
  exact ⟨d,p,by linarith⟩

lemma oscillation {a b c d : ℝ} (ac : |a-c| ≤ η/2) (bd : dist b d ≤ η/2) :
    |((a+b).toNNReal:ℝ)-((c+d).toNNReal:ℝ)| ≤ η := by
  have t := Real.lipschitzWith_toNNReal.dist_le_mul (a+b) (c+d)
  rw [NNReal.coe_one,one_mul] at t
  rw [← Real.dist_eq]
  change dist (a+b).toNNReal (c+d).toNNReal ≤ η
  refine t.trans ?_
  rw [Real.dist_eq,show a+b-(c+d) = (a-c)+(b-d) by ring]
  rw [Real.dist_eq] at bd
  exact (abs_add_le _ _).trans ((add_le_add ac bd).trans_eq (add_halves η))

lemma box_radius {J : ℕ} {x R : ℝ} (r : R+1 < J) (hx : x ∈ Icc (-(R+1)) (R+1)) :
    |x| < (J:ℝ) :=
  (abs_le.mpr hx).trans_lt r

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.shrink
#print axioms SHEUnified.Group12.Slice.shrink
#check SHEUnified.Group12.Slice.price_window
#print axioms SHEUnified.Group12.Slice.price_window
#check SHEUnified.Group12.Slice.price_interval
#print axioms SHEUnified.Group12.Slice.price_interval
#check SHEUnified.Group12.Slice.oscillation
#print axioms SHEUnified.Group12.Slice.oscillation
#check SHEUnified.Group12.Slice.box_radius
#print axioms SHEUnified.Group12.Slice.box_radius
