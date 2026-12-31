import Unified.LinearInputs16.DirichletSeries
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16
open Unified.Theory10

def positiveMeasure (μ : Measure ℝ) (g : ℝ → ℝ) : Measure ℝ := μ.withDensity (fun y => ENNReal.ofReal (g y))
def negativeMeasure (μ : Measure ℝ) (g : ℝ → ℝ) : Measure ℝ := μ.withDensity (fun y => ENNReal.ofReal (-g y))

theorem positiveMeasure_finite (μ : Measure ℝ) [IsFiniteMeasure μ] {g : ℝ → ℝ} {C : ℝ} (h : ∀ y, ‖g y‖ ≤ C) :
    IsFiniteMeasure (positiveMeasure μ g) := by
  refine ⟨?_⟩
  rw [positiveMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal C) fun y => ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (h y))).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)

theorem negativeMeasure_finite (μ : Measure ℝ) [IsFiniteMeasure μ] {g : ℝ → ℝ} {C : ℝ} (h : ∀ y, ‖g y‖ ≤ C) :
    IsFiniteMeasure (negativeMeasure μ g) :=
  positiveMeasure_finite μ (g:=fun y => -g y) (fun y => by simpa only [norm_neg] using h y)

theorem density_moment_diff (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g f : ℝ → ℝ} {C : ℝ} (hg : Measurable g) (hf : Measurable f)
    (h : ∀ y, ‖g y‖ ≤ C) (hF : ∀ y, ‖f y‖ ≤ 1) :
    (∫ y, f y ∂positiveMeasure μ g) - (∫ y, f y ∂negativeMeasure μ g) =
      ∫ y, g y * f y ∂μ := by
  let p : ℝ → ℝ := fun y => max (g y) 0 * f y
  let q : ℝ → ℝ := fun y => max (-g y) 0 * f y
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (h 0)
  have hp (y : ℝ) : ‖p y‖ ≤ C := by
    rw [show p y = max (g y) 0 * f y from rfl,norm_mul,Real.norm_of_nonneg (le_max_right ..)]
    exact (mul_le_of_le_one_right (le_max_right ..) (hF y)).trans (max_le ((le_abs_self _).trans (h y)) hC)
  have hq (y : ℝ) : ‖q y‖ ≤ C := by
    rw [show q y = max (-g y) 0 * f y from rfl,norm_mul,Real.norm_of_nonneg (le_max_right ..)]
    exact (mul_le_of_le_one_right (le_max_right ..) (hF y)).trans (max_le
      ((neg_le_abs _).trans (h y)) hC)
  have hpI : Integrable p μ := (integrable_const C).mono' ((hg.max measurable_const).mul hf).aestronglyMeasurable (ae_of_all _ hp)
  have hqI : Integrable q μ := (integrable_const C).mono' ((hg.neg.max measurable_const).mul hf).aestronglyMeasurable (ae_of_all _ hq)
  have hn : Measurable (fun y => ENNReal.ofReal (-g y)) := hg.neg.ennreal_ofReal
  rw [positiveMeasure,negativeMeasure,integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),integral_withDensity_eq_integral_toReal_smul hn
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]
  change (∫ y, p y ∂μ) - (∫ y, q y ∂μ) = _
  rw [← integral_sub hpI hqI]
  apply integral_congr_ae
  filter_upwards with y
  unfold p q
  by_cases hy : 0 ≤ g y
  · rw [max_eq_left hy,max_eq_right (by linarith : -g y ≤ 0),zero_mul,sub_zero]
  · rw [max_eq_right (le_of_not_ge hy),max_eq_left (by linarith : 0 ≤ -g y),zero_mul]
    ring

theorem positive_negative_disjoint (μ : Measure ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (h : negativeMeasure μ g ≤ positiveMeasure μ g) : negativeMeasure μ g = 0 := by
  let A := {y | g y < 0}
  have hA : MeasurableSet A := measurableSet_lt hg measurable_const
  have hz : positiveMeasure μ g A = 0 := by
    rw [positiveMeasure,withDensity_apply _ hA]
    apply (lintegral_eq_zero_iff hg.ennreal_ofReal).mpr 
    filter_upwards [ae_restrict_mem hA] with y hy
    exact ENNReal.ofReal_eq_zero.mpr (le_of_lt hy)
  have he : negativeMeasure μ g A = 0 := (nonpos_iff_eq_zero.mp ((h A).trans_eq hz))
  apply Measure.measure_univ_eq_zero.mp
  rw [negativeMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [negativeMeasure,withDensity_apply _ hA] at he
  rw [← lintegral_indicator hA] at he
  refine (lintegral_congr (fun y => ?_)).trans he
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    exact ENNReal.ofReal_eq_zero.mpr (by have hh : ¬ g y < 0 := hy; linarith)

theorem dirichlet_series_row {a b x : ℝ} (hab : a < b) (hx : x ∈ Ioo a b)
    {T : ℝ≥0} (hT : 0 < T) :
    (interval a b).trans canonicalWiener ((T:ℝ),x) =
      positiveMeasure (volume.restrict (Ioo a b)) (dirichletSeries a b T x) := by
  let μ := (interval a b).trans canonicalWiener ((T:ℝ),x)
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let g := dirichletSeries a b T x
  let p := positiveMeasure ν g
  let q := negativeMeasure ν g
  let C := (2/(b-a)) * ∑' n, dirichletDecay a b T n
  have hg : Measurable g := (dirichletSeries_continuous hab hT x).measurable
  have hb : ∀ y, ‖g y‖ ≤ C := dirichletSeries_bound hab hT x
  have hν : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioo]⟩
  have hp : IsFiniteMeasure p := positiveMeasure_finite ν hb
  have hq : IsFiniteMeasure q := negativeMeasure_finite ν hb
  have hμ : ∀ᵐ y ∂μ, y ∈ Ioo a b := canonical_trans_support (interval a b) ((T:ℝ),x)
  have hνD : ∀ᵐ y ∂ν, y ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hpD : ∀ᵐ y ∂p, y ∈ Ioo a b := (withDensity_absolutelyContinuous ν _).ae_le hνD
  have hqD : ∀ᵐ y ∂q, y ∈ Ioo a b := (withDensity_absolutelyContinuous ν _).ae_le hνD
  have hSumD : ∀ᵐ y ∂(μ+q), y ∈ Ioo a b := ae_add_measure_iff.mpr ⟨hμ,hqD⟩
  have hEq : μ+q = p := by
    apply dirichlet_mode_ext hab _ _ hSumD hpD
    intro m
    let f := dirichletMode a b m
    have hf : Measurable f := (dirichletMode_continuous a b m).measurable
    have hB : ∀ y, ‖f y‖ ≤ 1 := dirichletMode_bound a b m
    have hIμ : Integrable f μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hB)
    have hIq : Integrable f q := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hB)
    have he := density_moment_diff ν hg hf hb hB
    change (∫ y, f y ∂p) - (∫ y, f y ∂q) = ∫ y, g y * f y ∂ν at he
    have hs := dirichletSeries_moment hab hT x m
    have hk := killed_dirichlet_eigen hab hx T m
    change (∫ y, f y ∂μ) = dirichletDecay a b T m * dirichletMode a b m x at hk
    change (∫ y, g y * f y ∂ν) = dirichletDecay a b T m * dirichletMode a b m x at hs
    change (∫ y, f y ∂(μ+q)) = ∫ y, f y ∂p
    rw [integral_add_measure hIμ hIq,hk]
    linarith
  have hqle : q ≤ p := by
    rw [← hEq]
    exact Measure.le_add_left le_rfl
  have hq0 : q = 0 := positive_negative_disjoint ν hg hqle
  rw [hq0,add_zero] at hEq
  exact hEq

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.dirichlet_series_row
