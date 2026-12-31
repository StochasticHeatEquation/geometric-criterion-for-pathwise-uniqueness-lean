import Unified.Gaussian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Paths

open TopologicalSpace in
private theorem scalar_left {Y : ℝ≥0 → FiniteMeasure ℝ} (hy : IsCadlag Y)
    {g : FiniteMeasure ℝ → ℝ} (hg : Continuous g) :
    ∀ᵐ s ∂(volume : Measure ℝ), g (Y.leftLim s.toNNReal) = g (Y s.toNNReal) := by
  let iso (U : Set ℝ) := {t | t ∈ (g ∘ Y) ⁻¹' U ∧ 𝓝[(g ∘ Y) ⁻¹' U ∩ Iio t] t = ⊥}
  have hc : (⋃ U ∈ countableBasis ℝ, iso U).Countable :=
    (countable_countableBasis ℝ).biUnion (fun _ _ => countable_setOfPred_isolated_left_within)
  have hzero : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ (fun t : ℝ≥0 => (t:ℝ)) ''
      (⋃ U ∈ countableBasis ℝ, iso U) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using (hc.image NNReal.toReal).measure_zero (volume : Measure ℝ)
  filter_upwards [hzero] with s hs
  by_contra hn
  have sp : 0 < s := by
    by_contra! hp
    rw [Real.toNNReal_of_nonpos hp] at hn
    simp [Function.leftLim] at hn
  obtain ⟨A,B,hA,hB,ha,hb,hd⟩ := t2_separation hn
  obtain ⟨U,hU,hu,huB⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp (hB.mem_nhds hb)
  apply hs
  refine ⟨s.toNNReal, mem_iUnion₂.mpr ⟨U,hU,hu,?_⟩,Real.coe_toNNReal _ sp.le⟩
  rw [inter_comm, nhdsWithin_inter', ← disjoint_iff, disjoint_principal_right]
  have he := ((hg.tendsto _).comp (hy.tendsto_nhdsLT_leftLim s.toNNReal)).eventually (hA.mem_nhds ha)
  exact he.mono (fun t ht htu => disjoint_left.mp hd ht (huB htu))

private theorem ext_rat {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ q : ℚ, μ (Iic (q:ℝ)) = ν (Iic (q:ℝ))) : μ = ν := by
  apply Measure.ext_of_Iic
  intro a
  obtain ⟨q,hq,hgt,ht⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  let S := fun n => Iic (q n : ℝ)
  have ha : Antitone S := fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast hq.antitone h)
  have hS : (⋂ n, S n) = Iic a := by
    ext x
    rw [mem_iInter,mem_Iic]
    exact ⟨fun h => ge_of_tendsto ht (Eventually.of_forall h),
      fun h n => h.trans (hgt n).le⟩
  have lim (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Tendsto (ρ ∘ S) atTop (𝓝 (ρ (Iic a))) := by
    rw [← hS]
    exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Iic.nullMeasurableSet)
      ha ⟨0,measure_ne_top _ _⟩
  exact tendsto_nhds_unique (lim μ) ((lim ν).congr' (Eventually.of_forall fun n => (he (q n)).symm))


private theorem radius (n : ℕ) : (0:ℝ) < 1 / (n+1) := by positivity
private def probe (q : ℚ) (n : ℕ) (x : ℝ) := (thickenedIndicator (radius n) (Iic (q:ℝ)) x : ℝ)
private def readProbe (q : ℚ) (n : ℕ) (μ : FiniteMeasure ℝ) :=
  ∫ x, probe q n x ∂(μ : Measure ℝ)

private theorem continuous_probe (q : ℚ) (n : ℕ) : Continuous (readProbe q n) := by
  apply FiniteMeasure.continuous_integral_of_continuous_of_norm_le 1 (f := probe q n)
  · exact NNReal.continuous_coe.comp (thickenedIndicator (radius n) (Iic (q:ℝ))).continuous
  · intro x
    unfold probe
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr (thickenedIndicator_le_one (radius n) (Iic (q:ℝ)) x)

private theorem lim_probe (q : ℚ) (μ : FiniteMeasure ℝ) :
    Tendsto (fun n => readProbe q n μ) atTop (𝓝 ((μ : Measure ℝ).real (Iic (q:ℝ)))) :=
  tendsto_integral_thickenedIndicator_of_isClosed (μ : Measure ℝ) (F := Iic (q:ℝ))
    isClosed_Iic (δs := fun n => (1:ℝ)/(n+1)) radius tendsto_one_div_add_atTop_nhds_zero_nat

private theorem probe_ext {μ ν : FiniteMeasure ℝ}
    (he : ∀ q n, readProbe q n μ = readProbe q n ν) : μ = ν := by
  apply FiniteMeasure.toMeasure_injective
  apply ext_rat
  intro q
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact tendsto_nhds_unique (lim_probe q μ)
    ((lim_probe q ν).congr' (Eventually.of_forall fun n => (he q n).symm))

theorem current_eq_left {Y : ℝ≥0 → FiniteMeasure ℝ} (hy : IsCadlag Y) :
    ∀ᵐ s ∂(volume : Measure ℝ), Y s.toNNReal = Y.leftLim s.toNNReal := by
  filter_upwards [ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun n =>
    scalar_left hy (continuous_probe q n)))] with s hs
  exact (probe_ext hs).symm

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Process Ω} {u : Paths.Field Ω} {α : ℝ} {μ : FiniteMeasure ℝ}

theorem current_density (h : PathData P F α μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      (X s.toNNReal ω : Measure ℝ) = densityMeasure (u s.toNNReal ω) := by
  filter_upwards [h.cadlag, Measure.ae_ae_of_ae_prod h.leftDensity] with ω hy hu
  filter_upwards [ae_restrict_of_ae (current_eq_left hy),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hu] with s he hs
  exact (congrArg FiniteMeasure.toMeasure he).trans hs

theorem current_pair (h : PathData P F α μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ f : ℝ → ℝ,
      Gaussian.pair (X s.toNNReal ω) f = ∫ x, f x * (u s.toNNReal ω x : ℝ) := by
  filter_upwards [current_density h T] with ω hω
  filter_upwards [hω] with s hs
  intro f
  have hu : Measurable (u s.toNNReal ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := h.predictable
    exact hm.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  unfold Gaussian.pair
  rw [hs,densityMeasure,integral_withDensity_eq_integral_smul hu]
  simp only [NNReal.smul_def,smul_eq_mul,mul_comm]

end Unified.Mild
