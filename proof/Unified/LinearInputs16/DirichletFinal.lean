import Unified.LinearInputs16.DirichletLaw
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16
open Unified.Theory10

theorem dirichlet_series_negative_zero {a b x : ℝ} (hab : a < b) (hx : x ∈ Ioo a b)
    {T : ℝ≥0} (hT : 0 < T) :
    negativeMeasure (volume.restrict (Ioo a b)) (dirichletSeries a b T x) = 0 := by
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let g := dirichletSeries a b T x
  let p := positiveMeasure ν g
  let q := negativeMeasure ν g
  let C := (2/(b-a)) * ∑' n, dirichletDecay a b T n
  have hν : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioo]⟩
  have hg : Measurable g := (dirichletSeries_continuous hab hT x).measurable
  have hB : ∀ y, ‖g y‖ ≤ C := dirichletSeries_bound hab hT x
  have hp : IsFiniteMeasure p := positiveMeasure_finite ν hB
  have hq : IsFiniteMeasure q := negativeMeasure_finite ν hB
  have hνD : ∀ᵐ y ∂ν, y ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hqD : ∀ᵐ y ∂q, y ∈ Ioo a b := (withDensity_absolutelyContinuous ν _).ae_le hνD
  apply dirichlet_mode_ext hab q 0 hqD (by simp)
  intro m
  have hf := (dirichletMode_continuous a b m).measurable
  have he := density_moment_diff ν hg hf hB (dirichletMode_bound a b m)
  have hm := dirichletSeries_moment hab hT x m
  have hw := killed_dirichlet_eigen hab hx T m
  rw [dirichlet_series_row hab hx hT] at hw
  change (∫ y, dirichletMode a b m y ∂p) =
    dirichletDecay a b T m * dirichletMode a b m x at hw
  change (∫ y, dirichletMode a b m y ∂p) - (∫ y, dirichletMode a b m y ∂q) =
    ∫ y, g y * dirichletMode a b m y ∂ν at he
  change (∫ y, g y * dirichletMode a b m y ∂ν) =
    dirichletDecay a b T m * dirichletMode a b m x at hm
  rw [integral_zero_measure]
  linarith

theorem dirichlet_series_nonneg {a b x y : ℝ} (hab : a < b) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    {T : ℝ≥0} (hT : 0 < T) : 0 ≤ dirichletSeries a b T x y := by
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let g := dirichletSeries a b T x
  have hg : Continuous g := dirichletSeries_continuous hab hT x
  have hq : negativeMeasure ν g = 0 := dirichlet_series_negative_zero hab hx hT
  have hz := congrArg (fun μ : Measure ℝ => μ univ) hq
  rw [negativeMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hz
  have hm : Measurable (fun y => ENNReal.ofReal (-g y)) := hg.measurable.neg.ennreal_ofReal
  have hAE : ∀ᵐ y ∂ν, 0 ≤ g y := ((lintegral_eq_zero_iff hm).mp hz).mono fun z hz => by
    exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz)
  by_contra hn
  have hneg : g y < 0 := lt_of_not_ge hn
  let A := {z | g z < 0}
  have hA : IsOpen A := isOpen_lt hg continuous_const
  have hAE0 : ν A = 0 := by
    have he : {z | ¬ 0 ≤ g z} = A := by ext z; simp [A,not_le]
    have h0 := ae_iff.mp hAE
    rwa [he] at h0
  rw [show ν A = volume (A ∩ Ioo a b) from Measure.restrict_apply hA.measurableSet] at hAE0
  exact (ne_of_gt ((hA.inter isOpen_Ioo).measure_pos volume ⟨y,hneg,hy⟩)) hAE0

def analyticDirichletKernel (a b : ℝ) (T : ℝ≥0) (x y : ℝ) : ℝ :=
  if x ∈ Ioo a b ∧ y ∈ Ioo a b then dirichletSeries a b T x y else 0

theorem analyticDirichlet_symm (a b : ℝ) (T : ℝ≥0) (x y : ℝ) :
    analyticDirichletKernel a b T x y = analyticDirichletKernel a b T y x := by
  unfold analyticDirichletKernel
  by_cases hx : x ∈ Ioo a b <;> by_cases hy : y ∈ Ioo a b <;> simp only [hx,hy,and_true,and_false,true_and,false_and,ite_true,ite_false]
  exact dirichletSeries_symm a b T x y

theorem analyticDirichlet_nonneg {a b : ℝ} (hab : a < b) {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) :
    0 ≤ analyticDirichletKernel a b T x y := by
  unfold analyticDirichletKernel
  split_ifs with h
  · exact dirichlet_series_nonneg hab h.1 h.2 hT
  · exact le_rfl

theorem analyticDirichlet_meas {a b : ℝ} (hab : a < b) {T : ℝ≥0} (hT : 0 < T) (x : ℝ) :
    Measurable (analyticDirichletKernel a b T x) := by
  by_cases hx : x ∈ Ioo a b
  · have he : analyticDirichletKernel a b T x = (Ioo a b).indicator (dirichletSeries a b T x) := by
      funext y
      by_cases hy : y ∈ Ioo a b
      · rw [analyticDirichletKernel,if_pos ⟨hx,hy⟩,indicator_of_mem hy]
      · rw [analyticDirichletKernel,if_neg (fun h => hy h.2),indicator_of_notMem hy]
    rw [he]
    exact (dirichletSeries_continuous hab hT x).measurable.indicator measurableSet_Ioo
  · have he : analyticDirichletKernel a b T x = 0 := by
      funext y
      exact if_neg (fun h => hx h.1)
    rw [he]
    exact measurable_zero

theorem trans_outside {a b x : ℝ} (hx : x ∉ Ioo a b) (T : ℝ≥0) :
    (interval a b).trans canonicalWiener ((T:ℝ),x) = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [(interval a b).trans_eval canonicalWiener _ MeasurableSet.univ,preimage_univ,univ_inter]
  have he : ∀ᵐ w ∂canonicalWiener, w ∉ (interval a b).live ((T:ℝ),x) := by
    filter_upwards [canonicalWiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
    intro h
    have he := ((interval a b).live_iff ((T:ℝ),x) w).mp h 0 (by positivity)
    exact hx (by simpa [interval,hw] using he)
  have h0 := ae_iff.mp he
  simp only [not_not] at h0
  exact h0

theorem analyticDirichlet_row {a b : ℝ} (hab : a < b) {T : ℝ≥0} (hT : 0 < T) (x : ℝ) :
    volume.withDensity (fun y => ENNReal.ofReal (analyticDirichletKernel a b T x y)) =
      (interval a b).trans canonicalWiener ((T:ℝ),x) := by
  by_cases hx : x ∈ Ioo a b
  · rw [dirichlet_series_row hab hx hT,positiveMeasure]
    ext B hB
    rw [withDensity_apply _ hB,withDensity_apply _ hB,Measure.restrict_restrict hB,
      ← lintegral_indicator (hB.inter measurableSet_Ioo),← lintegral_indicator hB]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ B
    · by_cases hyD : y ∈ Ioo a b
      · rw [indicator_of_mem hy,indicator_of_mem (show y ∈ B ∩ Ioo a b from ⟨hy,hyD⟩),analyticDirichletKernel,if_pos ⟨hx,hyD⟩]
      · rw [indicator_of_mem hy,indicator_of_notMem (show y ∉ B ∩ Ioo a b from fun h => hyD h.2),analyticDirichletKernel,if_neg (fun h => hyD h.2),ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show y ∉ B ∩ Ioo a b from fun h => hy h.1)]
  · rw [trans_outside hx T]
    have he : (fun y => ENNReal.ofReal (analyticDirichletKernel a b T x y)) = 0 := by
      funext y
      rw [analyticDirichletKernel,if_neg (fun h => hx h.1),ENNReal.ofReal_zero]
      rfl
    rw [he,withDensity_zero]

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.analyticDirichlet_row
#print axioms Unified.LinearInputs16.analyticDirichlet_symm
#print axioms Unified.LinearInputs16.analyticDirichlet_nonneg
