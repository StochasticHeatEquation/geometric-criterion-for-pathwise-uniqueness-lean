import Unified.Theory05.BorelOpen

noncomputable section
namespace Theory05.Walsh.Shift.Borel
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

variable {f : ℝ → ℝ} {C : ℝ}

/-- The same Gaussian convolution as Mild.heat, without continuity of the test. -/
def convolve (f : ℝ → ℝ) (s : ℝ≥0) (x : ℝ) :=
  ∫ z, f (Real.sqrt s * z + x) ∂gaussianReal 0 1

theorem at_zero (f : ℝ → ℝ) : convolve f 0 = f := by
  funext x
  simp [convolve]

theorem on_continuous (f : ℝ →ᵇ ℝ) (s : ℝ≥0) : convolve f s = heat f s := rfl

theorem heat_meas (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (s : ℝ≥0) :
    Measurable (convolve f s) := by
  have h : Measurable (fun p : ℝ × ℝ => f (Real.sqrt s * p.2 + p.1)) :=
    hf.comp ((measurable_const.mul measurable_snd).add measurable_fst)
  convert (h.ennreal_ofReal.lintegral_prod_right' (ν := gaussianReal 0 1)).ennreal_toReal using 1
  funext x
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => hp _)
    (hf.comp ((measurable_const.mul measurable_id).add measurable_const)).aestronglyMeasurable

theorem bounded_int (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ C)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hp x)).trans_le (hb x))

theorem heat_int (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ C)
    (s : ℝ≥0) (μ : FiniteMeasure ℝ) : Integrable (convolve f s) (μ : Measure ℝ) := by
  refine (integrable_const C).mono' (heat_meas hf hp s).aestronglyMeasurable ?_
  exact ae_of_all _ fun x =>
    (norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun z => f (Real.sqrt s * z + x))
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hp _)).trans_le (hb _))).trans_eq (by simp)

def target (μ : FiniteMeasure ℝ) (s : ℝ≥0) (K : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp K) •
    (((μ : Measure ℝ).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => Real.sqrt s * p.2 + p.1))

theorem target_finite (μ : FiniteMeasure ℝ) (s : ℝ≥0) (K : ℝ) :
    IsFiniteMeasure (target μ s K) := by
  constructor
  rw [target,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem target_read (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ C)
    (μ : FiniteMeasure ℝ) (s : ℝ≥0) (K : ℝ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂target μ s K) =
      ENNReal.ofReal (Real.exp K * pair μ (convolve f s)) := by
  have hm : Measurable (fun p : ℝ × ℝ => Real.sqrt s * p.2 + p.1) :=
    (measurable_const.mul measurable_snd).add measurable_fst
  rw [target,lintegral_smul_measure,smul_eq_mul,lintegral_map hf.ennreal_ofReal hm,
    lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f (Real.sqrt s * p.2 + p.1)))
      (hf.ennreal_ofReal.comp hm).aemeasurable,
    ENNReal.ofReal_mul (Real.exp_pos K).le,pair,
    ofReal_integral_eq_lintegral_ofReal (heat_int hf hp hb s μ)
      (ae_of_all _ fun x => integral_nonneg fun _ => hp _)]
  congr 1
  apply lintegral_congr
  intro x
  have hi : Integrable (fun z => f (Real.sqrt s * z + x)) (gaussianReal 0 1) :=
    bounded_int (hf.comp ((measurable_const.mul measurable_id).add measurable_const))
      (fun z => hp _) (fun z => hb _) _
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => hp _)).symm

end Theory05.Walsh.Shift.Borel
