import Unified.Theory05.WalshTerminal
import Unified.Paths
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

open Unified

/-- The control of short-spatial-control-proof, on the fixed interval (0,δ]. -/
def kernel (A : ℝ → ℝ) (u : Paths.Field Ω) (γ N : ℝ) (δ : ℝ≥0) : Field Ω :=
  timeWindow 0 δ (fun s ω y => if (u s ω y:ℝ) ≤ N then
    A y * (u s ω y:ℝ) ^ (1-γ) / (Real.sqrt 2 * (δ:ℝ)) else 0)

variable {A : ℝ → ℝ} {u : Paths.Field Ω} {γ N : ℝ} {δ : ℝ≥0}

theorem kernel_pred (ha : Measurable A) (hu : Paths.PredictableField F.predictable u)
    (γ N : ℝ) (δ : ℝ≥0) : PredictableField F (kernel A u γ N δ) := by
  apply PredictableField.timeWindow
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have hv := NNReal.continuous_coe.measurable.comp h
  exact Measurable.ite (measurableSet_le hv measurable_const)
    (((ha.comp measurable_snd).mul (hv.pow_const (1-γ))).div_const _) measurable_const

omit m in
theorem drift (A : ℝ → ℝ) (u : Paths.Field Ω) (γ N : ℝ)
    (δ : ℝ≥0) (s : ℝ≥0) (hs : s ∈ Ioc 0 δ) (ω : Ω) (y : ℝ) :
    Real.sqrt 2 * (u s ω y:ℝ) ^ γ * kernel A u γ N δ s ω y =
      if (u s ω y:ℝ) ≤ N then A y * (u s ω y:ℝ) / (δ:ℝ) else 0 := by
  simp only [kernel,timeWindow,ite_eq_left hs]
  split
  · have h : (u s ω y:ℝ) ^ γ * (u s ω y:ℝ) ^ (1-γ) = (u s ω y:ℝ) := by
      have hx : 0 ≤ (u s ω y:ℝ) := (u s ω y).2
      refine (Real.rpow_add' hx (show γ + (1-γ) ≠ 0 by ring_nf; norm_num)).symm.trans ?_
      rw [show γ + (1-γ) = 1 by ring, Real.rpow_one]
    have hδ : (0:ℝ) < δ := NNReal.coe_pos.mpr (hs.1.trans_le hs.2)
    have h2 : 0 < Real.sqrt 2 := by positivity
    field_simp
    linear_combination A y * h
  · simp

def major (A : ℝ → ℝ) (γ N : ℝ) (δ : ℝ≥0) (y : ℝ) :=
  (N ^ (1-γ) / (Real.sqrt 2 * (δ:ℝ))) * A y

omit m in
theorem kernel_bound (A : ℝ → ℝ) (u : Paths.Field Ω) (hg : γ ≤ 1) (N : ℝ)
    (δ s : ℝ≥0) (ω : Ω) (y : ℝ) :
    |kernel A u γ N δ s ω y| ≤ |major A γ N δ y| := by
  simp only [kernel,timeWindow,major]
  split_ifs with hs hv
  · rw [div_mul_eq_mul_div,abs_div,abs_div,abs_mul,abs_mul,mul_comm |A y|]
    simp only [abs_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hx : 0 ≤ (u s ω y:ℝ) := (u s ω y).2
    rw [abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg (Real.rpow_nonneg (hx.trans hv) _)]
    exact Real.rpow_le_rpow hx hv (sub_nonneg.mpr hg)
  all_goals rw [abs_zero]; exact abs_nonneg _

def rate (A : ℝ → ℝ) (γ N : ℝ) (δ : ℝ≥0) := ∫⁻ y, ‖major A γ N δ y ^ 2‖ₑ

theorem finite_rate (ha : Continuous A) (hs : HasCompactSupport A) (γ N : ℝ) (δ : ℝ≥0) :
    rate A γ N δ ≠ ∞ := by
  have hi : MemLp A 2 volume := ha.memLp_of_hasCompactSupport hs
  have hm : MemLp (major A γ N δ) 2 volume := hi.const_mul _
  exact (hasFiniteIntegral_iff_eNorm.mp
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm).hasFiniteIntegral).ne

omit m in
theorem rate_bound (A : ℝ → ℝ) (u : Paths.Field Ω) (hg : γ ≤ 1)
    (N : ℝ) (δ : ℝ≥0) (ω : Ω) (s : ℝ) :
    spatialEnergy (kernel A u γ N δ) ω s ≤ rate A γ N δ := by
  apply lintegral_mono
  intro y
  simp only [Real.eNorm_eq_ofReal (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact sq_le_sq.mpr (kernel_bound A u hg N δ s.toNNReal ω y)

theorem kernel_local (P : Measure Ω) (ha : Continuous A) (hs : HasCompactSupport A)
    (u : Paths.Field Ω) (hg : γ ≤ 1) (N : ℝ) (δ : ℝ≥0) :
    LocallySquareIntegrable P (kernel A u γ N δ) := by
  intro t
  apply ae_of_all
  intro ω
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (μ := volume.restrict (Ioc (0:ℝ) t))
    (rate_bound A u hg N δ ω))
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top (finite_rate ha hs γ N δ) measure_Ioc_lt_top.ne

#print axioms kernel_local
end Theory05.Walsh
