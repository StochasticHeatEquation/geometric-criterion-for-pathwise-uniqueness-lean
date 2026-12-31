import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Unified.Theory09

def corr (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t, f t * f (t - s)

private def shift : C(ℝ, C(ℝ, ℝ)) :=
  (⟨fun p : ℝ × ℝ => p.2 - p.1, by fun_prop⟩ : C(ℝ × ℝ, ℝ)).curry

private theorem mp (s : ℝ) : MeasurePreserving (shift s) volume volume := by
  change MeasurePreserving (fun t : ℝ => t - s) volume volume
  simp only [sub_eq_add_neg]
  exact measurePreserving_add_right _ _

theorem corr_inner {f : ℝ → ℝ} (hf : MemLp f 2 volume) (s : ℝ) :
    corr f s = ⟪Lp.compMeasurePreserving (shift s) (mp s) (hf.toLp f), hf.toLp f⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hf.toLp f) (mp s),
    (mp s).quasiMeasurePreserving.ae hf.coeFn_toLp] with t ht h1 h2
  rw [Real.inner_apply, h1, ht]
  change f t * f (t - s) = hf.toLp f (shift s t) * f t
  rw [h2, mul_comm]
  rfl

theorem corr_continuous {f : ℝ → ℝ} (hf : MemLp f 2 volume) : Continuous (corr f) := by
  rw [funext (corr_inner hf)]
  exact ((continuous_const (y := hf.toLp f)).compMeasurePreservingLp
    shift.continuous mp (by simp)).inner continuous_const

theorem corr_zero (f : ℝ → ℝ) : corr f 0 = ∫ t, f t ^ 2 := by
  simp [corr, sq]

theorem corr_bound {f : ℝ → ℝ} (hf : MemLp f 2 volume) (s : ℝ) :
    |corr f s| ≤ ∫ t, f t ^ 2 := by
  rw [corr_inner hf, ← corr_zero, corr_inner hf]
  have hz : Lp.compMeasurePreserving (shift 0) (mp 0) (hf.toLp f) = hf.toLp f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) (mp 0)] with t ht
    rw [ht]
    change hf.toLp f (t - 0) = _
    rw [sub_zero]
  rw [hz, real_inner_self_eq_norm_sq, sq]
  simpa only [Lp.norm_compMeasurePreserving] using
    abs_real_inner_le_norm (Lp.compMeasurePreserving (shift s) (mp s) (hf.toLp f)) (hf.toLp f)

#print axioms corr_bound
#print axioms corr_continuous
end Unified.Theory09

namespace Unified.Theory09

variable (κ : Measure ℝ) [IsProbabilityMeasure κ]

/-- The inner integral is convolution with the law of ηr for r of law κ. -/
def diagonal (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ t, f t * (∫ r, f (t - η * r) ∂κ)

theorem diagonal_eq {f : ℝ → ℝ} (hm : Measurable f) (hf : MemLp f 2 volume) (η : ℝ) :
    diagonal κ f η = ∫ r, corr f (η * r) ∂κ := by
  let g := fun r t : ℝ => f t * f (t - η * r)
  have hg : Measurable (Function.uncurry g) := by
    unfold g Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry g) (κ.prod volume) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with r
      exact hf.integrable_mul (hf.comp_measurePreserving (mp (η * r)))
    · refine (integrable_const (μ := κ) (∫ t, |f t| ^ 2)).mono'
        hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards with r
      simp only [Function.uncurry, g, Real.norm_eq_abs, abs_mul]
      have ha : MemLp (fun t => |f t|) 2 volume := hf.norm
      exact corr_bound ha (η * r)
  unfold diagonal
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap (f := g) hi).symm

theorem diagonal_bound {f : ℝ → ℝ} (hm : Measurable f) (hf : MemLp f 2 volume) (η : ℝ) :
    |diagonal κ f η| ≤ ∫ t, f t ^ 2 := by
  rw [diagonal_eq κ hm hf, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_trans (b := ∫ _ : ℝ, (∫ t, f t ^ 2) ∂κ)
  · apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const _)
    filter_upwards with r
    exact (Real.norm_eq_abs _).le.trans (corr_bound hf _)
  · simp

theorem diagonal_limit {f : ℝ → ℝ} (hm : Measurable f) (hf : MemLp f 2 volume) :
    Tendsto (diagonal κ f) (𝓝 0) (𝓝 (∫ t, f t ^ 2)) := by
  rw [funext (diagonal_eq κ hm hf)]
  have he : (∫ _ : ℝ, corr f 0 ∂κ) = ∫ t, f t ^ 2 := by simp [corr_zero]
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∫ t, f t ^ 2)
    (.of_forall fun η => ((corr_continuous hf).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (.of_forall fun η => .of_forall fun r => (Real.norm_eq_abs _).le.trans (corr_bound hf _))
    (integrable_const _) ?_
  filter_upwards with r
  simpa only [Function.comp_def, Pi.mul_apply, id_eq, zero_mul] using ((corr_continuous hf).comp
    (continuous_id.mul (continuous_const (y := r)))).tendsto (0 : ℝ)

/-- μ may be the stopped space-time measure. No uniform bound on the
density is needed, just integrability of the squared-density clock. -/
theorem stopped_diagonal_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry f))
    (hf : ∀ᵐ ω ∂μ, MemLp (f ω) 2 volume)
    (hclock : Integrable (fun ω => ∫ t, f ω t ^ 2) μ) :
    Tendsto (fun η => ∫ ω, diagonal κ (f ω) η ∂μ) (𝓝 0)
      (𝓝 (∫ ω, ∫ t, f ω t ^ 2 ∂volume ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun η => ?_)
    (.of_forall fun η => ?_) hclock ?_
  · have h : Measurable (fun p : (Ω × ℝ) × ℝ => f p.1.1 (p.1.2 - η * p.2)) :=
      hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub
        (measurable_const.mul measurable_snd)))
    exact (hm.mul (h.stronglyMeasurable.integral_prod_right' (ν := κ)).measurable).aestronglyMeasurable.integral_prod_right'
  · filter_upwards [hf] with ω hω
    exact (Real.norm_eq_abs _).le.trans (diagonal_bound κ (hm.comp measurable_prodMk_left) hω η)
  · filter_upwards [hf] with ω hω
    exact diagonal_limit κ (hm.comp measurable_prodMk_left) hω

#print axioms diagonal_eq
#print axioms diagonal_bound
#print axioms stopped_diagonal_limit
end Unified.Theory09
