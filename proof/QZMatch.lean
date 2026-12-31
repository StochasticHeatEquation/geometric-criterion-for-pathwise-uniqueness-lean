import QZConditions
import Unified.Theory07.DensityTest
import Unified.R7.Support24

/-! Match the physical transform and the continuous polynomial quotient,
including the removable value at zero. -/
noncomputable section
open MeasureTheory Set
namespace Unified.QuantZoom
open Gen.Par (ev)
open SHEUnified.R1 (paperKernel)
variable {α j k : ℝ}

theorem density_exists : ∃ f, Dens f := by
  let I := Icc (-1:ℝ) 1
  have hm : MeasurableSet I := measurableSet_Icc
  have ne : volume I ≠ 0 := by
    change volume (Icc (-1:ℝ) 1) ≠ 0
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have h := Theory07.uniform_test (R:=1) hm (Subset.refl _) ne
  refine ⟨Theory07.uniform I,h.toDensity,?_⟩
  have e : (fun t => Theory07.uniform I t * t^2) =
      I.indicator (fun t => (volume.real I)⁻¹*t^2) := by
    funext t
    by_cases ht : t ∈ I <;> simp [Theory07.uniform,ht]
  rw [e,integrable_indicator_iff hm]
  exact (show Continuous (fun t : ℝ => (volume.real I)⁻¹*t^2) from by
    fun_prop).continuousOn.integrableOn_compact isCompact_Icc


theorem match_transform (r : Regime α j k) (B : Polynomial ℝ) (v : ℝ) :
    B.eval v - (∫ s in Ioi (0:ℝ), paperKernel ((2*k+1)⁻¹) (j-1) s *
      CertSign.shift (CertSign.D (ev B)) v s) = R j k B v := by
  rw [D_eval,← show x₀ k = (2*k+1)⁻¹ by exact one_div _]
  unfold R
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change paperKernel (x₀ k) (β j) s * CertSign.shift (ev (diffP B)) v s = _
  rw [SHEUnified.R1.paper_kernel_eq r.xrange r.brange hs,term,CertSign.shift,inv_pow]
  rfl

/-- The quotient fields are continuous, so equality off zero fixes their
value at the endpoint without any assumption on a chosen representative. -/
theorem match_N (j k : ℝ) (B : Polynomial ℝ) (i : ℕ) (hz : i = 0 → B.eval 0 = 0)
    {q : ℝ → ℝ} (hc : Continuous q)
    (spec : ∀ v, v * q v = (1-v) * (ev (diffP^[i] B) v)) (v : ℝ) :
    (17/25:ℝ) * (d j k)^i * q v = N j k i B v := by
  have e : (fun y => (17/25:ℝ) * (d j k)^i * q y) = N j k i B := by
    refine Continuous.ext_on (dense_compl_singleton (0:ℝ)) (continuous_const.mul hc)
      (N_continuous j k i B hz) ?_
    intro y hy
    have ne : y ≠ 0 := hy
    change _ * q y = _
    simp only [N,ite_eq_right ne]
    have qy := spec y
    unfold ev at qy
    unfold shapeL
    rw [mul_assoc (17/25 * d j k ^ i) (1-y),← mul_div_assoc,← qy,mul_div_cancel_left₀ _ ne]
  exact congrFun e v

end Unified.QuantZoom
end
