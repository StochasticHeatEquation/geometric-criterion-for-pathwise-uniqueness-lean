import Unified.HeatContinuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory Set Filter Real SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Conv

abbrev Space : Type := Lp ℝ 2 (volume : Measure (ℝ × ℝ))
scoped instance : MeasurableSpace Space := borel Space
scoped instance : BorelSpace Space := ⟨rfl⟩
scoped instance : SecondCountableTopology Space := by
  let _ : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

private def reflect (T : ℝ≥0) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.subLeft (T:ℝ)).prodCongr (MeasurableEquiv.refl _)

private theorem reflect_preserving (T : ℝ≥0) :
    MeasurePreserving (reflect T) volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (volume.measurePreserving_sub_left (T:ℝ)).prod (MeasurePreserving.id volume)

private theorem mem (T v : ℝ≥0) (y : ℝ) :
    MemLp (convolutionKernel (T-v : ℝ≥0) y ∘ reflect T) 2 volume :=
  (HeatContinuity.kernel_L2 (T-v).val_nonneg y).comp_measurePreserving (reflect_preserving T)

def atom (T v : ℝ≥0) (y : ℝ) : Space := (mem T v y).toLp _

theorem atom_ae (T v : ℝ≥0) (y : ℝ) :
    atom T v y =ᵐ[volume] fun p => if (v:ℝ) < p.1 ∧ p.1 < (T:ℝ)
      then heatKernel (p.1 - v) (y-p.2) else 0 := by
  refine (mem T v y).coeFn_toLp.trans (Eventually.of_forall fun p => ?_)
  change convolutionKernel (T-v : ℝ≥0) y ((T:ℝ)-p.1,p.2) = _
  simp only [convolutionKernel]
  by_cases h : v ≤ T
  · rw [NNReal.coe_sub h]
    split_ifs <;> first | rfl | (exfalso; push Not at *; grind) |
      (congr 1; ring)
  · rw [tsub_eq_zero_of_le (le_of_not_ge h),NNReal.coe_zero]
    have hv : (T:ℝ) < v := lt_of_not_ge h
    split_ifs <;> grind

private theorem norm_sq (f : Space) : ‖f‖^2 = ∫ p, (f p)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp

theorem atom_norm_sq (T v : ℝ≥0) (y : ℝ) :
    ‖atom T v y‖^2 = √((T:ℝ)-v) / √π := by
  rw [norm_sq]
  have he : (∫ p, (atom T v y p)^2) =
      ∫ p, convolutionKernel (T-v : ℝ≥0) y (reflect T p) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [(mem T v y).coeFn_toLp] with p hp using congrArg (· ^ 2) hp
  rw [he,(reflect_preserving T).integral_comp' (fun p => convolutionKernel (T-v : ℝ≥0) y p ^ 2)]
  refine (integral_sq_convolutionKernel (t := ((T-v:ℝ≥0):ℝ)) (T-v).val_nonneg y).trans ?_
  by_cases h : v ≤ T
  · rw [NNReal.coe_sub h]
  · rw [tsub_eq_zero_of_le (le_of_not_ge h),NNReal.coe_zero,Real.sqrt_zero,
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (show (T:ℝ) ≤ v from (lt_of_not_ge h).le))]

theorem atom_bdd (T : ℝ≥0) : ∃ C : ℝ, ∀ v y, ‖atom T v y‖ ≤ C := by
  refine ⟨√(√(T:ℝ)/√π),fun v y => ?_⟩
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [atom_norm_sq,Real.sq_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self _ v.val_nonneg))
    (Real.sqrt_nonneg _)

private theorem dist_atom (T v w : ℝ≥0) (x y : ℝ) :
    dist (atom T v x) (atom T w y) =
      √(∫ p, (convolutionKernel (T-v : ℝ≥0) x p - convolutionKernel (T-w : ℝ≥0) y p)^2) := by
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sq,
    ← (reflect_preserving T).integral_comp' (fun p =>
      (convolutionKernel (T-v : ℝ≥0) x p - convolutionKernel (T-w : ℝ≥0) y p)^2)]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (atom T v x) (atom T w y),
    (mem T v x).coeFn_toLp,(mem T w y).coeFn_toLp] with p hs hv hw
  dsimp only [Pi.sub_apply] at hs
  rw [hs]
  exact congrArg (· ^ 2) (congrArg₂ (· - ·) hv hw)

theorem continuous_atom (T : ℝ≥0) : Continuous (Function.uncurry (atom T)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v,y⟩
  let U := fun p : ℝ≥0 × ℝ => √(2 * √(|((T-p.1:ℝ≥0):ℝ) - ((T-v:ℝ≥0):ℝ)| / 2) / √π) +
    √(∫ r, (convolutionKernel (T-v:ℝ≥0) p.2 r - convolutionKernel (T-v:ℝ≥0) y r)^2)
  have hu : Continuous U := by
    have ha : Continuous (fun p : ℝ≥0 × ℝ =>
        √(2 * √(|((T-p.1:ℝ≥0):ℝ) - ((T-v:ℝ≥0):ℝ)| / 2) / √π)) := by fun_prop
    exact ha.add (((continuous_integral_sq_sub_convolutionKernel_space
      (T-v).val_nonneg y).comp continuous_snd).sqrt)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (g := U) ?_ ?_
  · filter_upwards with p
    apply (dist_triangle _ (atom T v p.2) _).trans
    simp only [Function.uncurry,dist_atom,U]
    exact add_le_add (Real.sqrt_le_sqrt (HeatContinuity.time_bound
      (T-v).val_nonneg (T-p.1).val_nonneg _)) le_rfl
  · simpa [U] using hu.tendsto (v,y)

theorem measurable_atom (T : ℝ≥0) : Measurable (Function.uncurry (atom T)) :=
  (continuous_atom T).measurable

end Unified.Conv
