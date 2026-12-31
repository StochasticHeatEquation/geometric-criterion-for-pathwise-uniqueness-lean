import Unified.TailBasis
import Unified.TailReconstruct
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open scoped InnerProductSpace
variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (b : HilbertBasis ι ℝ E) {r T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ → E}

theorem clock_mono {K : Type*} [NormedAddCommGroup K] {J : ℝ≥0 → Ω → ℝ → K}
    (ha : 0 ≤ a) (h : ∀ s ω y, ‖J s ω y‖ ≤ ‖H s ω y‖) (r T : ℝ≥0) (ω : Ω) :
    clock a r T J ω ≤ clock a r T H ω :=
  lintegral_mono fun _ => lintegral_mono fun _ =>
    ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr (h _ _ _)) ha

theorem component_le (i : ι) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖component b H i s ω y‖ ≤ ‖H s ω y‖ := by
  simpa [component,b.orthonormal.norm_eq_one] using norm_inner_le_norm (𝕜 := ℝ) (b i) (H s ω y)

theorem rem_pred (h : Pred F H) (u : Finset ι) : Pred F (remField b u H) :=
  h.comp (f := resid b u) (by unfold resid; fun_prop)

theorem prod_clock (h : Pred F H) (a : ℝ) (r T : ℝ≥0) (ω : Ω) :
    clock a r T H ω = ∫⁻ p : ℝ × ℝ, ‖H p.1.toNNReal ω p.2‖ₑ ^ a
      ∂((volume.restrict (Ioc (r:ℝ) T)).prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => ‖H p.1.toNNReal ω p.2‖ₑ ^ a) :=
    (h.meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const a
  exact (lintegral_prod _ hm.aemeasurable).symm

variable [Countable ι]

theorem rem_clock (h : Pred F H) (ha : 0 < a) {ω : Ω} (hf : clock a r T H ω ≠ ∞) :
    Tendsto (fun u => clock a r T (remField b u H) ω) atTop (𝓝 0) := by
  simp_rw [fun u => prod_clock (rem_pred b h u) a r T ω]
  rw [prod_clock h] at hf
  have hm (u : Finset ι) : Measurable (fun p : ℝ × ℝ =>
      ‖remField b u H p.1.toNNReal ω p.2‖ₑ ^ a) :=
    (((rem_pred b h u).meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const a)
  have ht := tendsto_lintegral_filter_of_dominated_convergence (l := atTop)
    (f := fun _ => 0) _ (Eventually.of_forall hm)
    (Eventually.of_forall fun u => ae_of_all _ fun p =>
      ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr (resid_le b u _)) ha.le) hf
    (ae_of_all _ fun p => by
      simpa only [remField,eNorm_zero,ENNReal.zero_rpow_of_pos ha] using
        ((resid_tendsto b (H p.1.toNNReal ω p.2)).eNorm.ennrpow_const a))
  simpa using ht

variable [IsProbabilityMeasure P]

theorem rem_small (h : Pred F H) (ha : 0 < a)
    (hf : ∀ᵐ ω ∂P, clock a r T H ω ≠ ∞)
    {C L : ℝ≥0∞} (hC : C ≠ ∞) (hL : L ≠ 0) :
    Tendsto (fun u => C * ∫⁻ ω, min 1 (clock a r T (remField b u H) ω / L) ∂P)
      atTop (𝓝 0) := by
  have hm (u : Finset ι) : Measurable (fun ω => min 1 (clock a r T (remField b u H) ω / L)) :=
    measurable_const.min (((rem_pred b h u).clock a r T).div_const _)
  have ht := tendsto_lintegral_filter_of_dominated_convergence (l := atTop)
    (f := fun _ => 0) (fun _ => 1) (Eventually.of_forall hm)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => min_le_left ..)
    (by simp : (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂P) ≠ ∞) (hf.mono fun ω hw => by
      have hh := ENNReal.Tendsto.mul_const (b:=L⁻¹) (rem_clock b h ha hw) (Or.inr (ENNReal.inv_ne_top.mpr hL))
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1:ℝ≥0∞))).min hh)
  simpa using ENNReal.Tendsto.const_mul ht (Or.inr hC)

end Unified.Tail
