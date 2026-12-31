import Unified.LinearInputs16.CompactMoment
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16

def trigMoment (m n : ℕ) (y : ℝ) : ℝ := Real.cos y ^ m * Real.sin ((n:ℝ)*y)

theorem trigMoment_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (m n : ℕ) :
    Integrable (trigMoment m n) μ := by
  have hm : Measurable (trigMoment m n) := by unfold trigMoment; fun_prop
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [trigMoment,Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg _) (Real.abs_sin_le_one _)

theorem trigMoment_recur (m n : ℕ) (y : ℝ) :
    trigMoment (m+1) (n+1) y = (trigMoment m (n+2) y + trigMoment m n y)/2 := by
  unfold trigMoment
  rw [pow_succ]
  have he1 : ((↑(n+2):ℝ)*y) = (↑(n+1):ℝ)*y+y := by push_cast; ring
  have he2 : ((↑n:ℝ)*y) = (↑(n+1):ℝ)*y-y := by push_cast; ring
  rw [he1,he2,Real.sin_add,Real.sin_sub]
  ring

theorem trigMoment_eq (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ y, Real.sin ((n+1:ℕ)*y) ∂μ) =
      ∫ y, Real.sin ((n+1:ℕ)*y) ∂ν) :
    ∀ m n : ℕ, (∫ y, trigMoment m n y ∂μ) = ∫ y, trigMoment m n y ∂ν := by
  intro m
  induction m with
  | zero =>
      intro n
      cases n with
      | zero => simp [trigMoment]
      | succ n => simpa [trigMoment] using h n
  | succ m ih =>
      intro n
      cases n with
      | zero => simp [trigMoment]
      | succ n =>
          simp only [trigMoment_recur]
          rw [integral_div,integral_div,
            integral_add (trigMoment_integrable μ m (n+2)) (trigMoment_integrable μ m n),
            integral_add (trigMoment_integrable ν m (n+2)) (trigMoment_integrable ν m n),ih,ih]

def sineDensity (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.sin y)

theorem sineDensity_meas : Measurable sineDensity := Real.continuous_sin.measurable.ennreal_ofReal

theorem sineDensity_le_one (y : ℝ) : sineDensity y ≤ 1 := by
  rw [sineDensity,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.sin_le_one _)

def sineCosMeasure (μ : Measure ℝ) : Measure ℝ := (μ.withDensity sineDensity).map Real.cos

theorem sine_density_le (μ : Measure ℝ) : μ.withDensity sineDensity ≤ μ := by
  calc
    μ.withDensity sineDensity ≤ μ.withDensity 1 := withDensity_mono (ae_of_all _ sineDensity_le_one)
    _ = μ := withDensity_one

instance sineDensity_finite (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (μ.withDensity sineDensity) :=
  ⟨by
    exact lt_of_le_of_lt (sine_density_le μ Set.univ) (measure_lt_top μ Set.univ)⟩

instance sineCos_finite (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (sineCosMeasure μ) :=
  ⟨by
    rw [sineCosMeasure, Measure.map_apply Real.continuous_cos.measurable MeasurableSet.univ, preimage_univ]
    exact measure_lt_top (μ.withDensity sineDensity) _⟩

theorem sineCos_support (μ : Measure ℝ) : ∀ᵐ x ∂sineCosMeasure μ, x ∈ Icc (-1:ℝ) 1 := by
  apply ae_iff.mpr
  change sineCosMeasure μ (Icc (-1:ℝ) 1)ᶜ = 0
  rw [sineCosMeasure,Measure.map_apply Real.continuous_cos.measurable measurableSet_Icc.compl]
  have he : Real.cos ⁻¹' (Icc (-1:ℝ) 1)ᶜ = ∅ := by
    ext y
    simp [Real.neg_one_le_cos,Real.cos_le_one]
  rw [he,measure_empty]

theorem sineCos_moment (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Ioo (0:ℝ) Real.pi) (m : ℕ) :
    (∫ x, x^m ∂sineCosMeasure μ) = ∫ y, trigMoment m 1 y ∂μ := by
  rw [sineCosMeasure,integral_map Real.continuous_cos.measurable.aemeasurable
    (show Measurable (fun x : ℝ => x^m) from measurable_id.pow_const _).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul sineDensity_meas (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hμ] with y hy
  simp only [sineDensity,trigMoment,ENNReal.toReal_ofReal (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2.le),
    smul_eq_mul,Nat.cast_one,one_mul]
  ring

theorem sineCos_recover (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Ioo (0:ℝ) Real.pi) :
    (sineCosMeasure μ).map Real.arccos = μ.withDensity sineDensity := by
  rw [sineCosMeasure,Measure.map_map Real.continuous_arccos.measurable Real.continuous_cos.measurable]
  have hA : ∀ᵐ y ∂μ.withDensity sineDensity, y ∈ Ioo (0:ℝ) Real.pi :=
    (withDensity_absolutelyContinuous μ sineDensity).ae_le hμ
  have he : Real.arccos ∘ Real.cos =ᵐ[μ.withDensity sineDensity] id := by
    filter_upwards [hA] with y hy
    exact Real.arccos_cos hy.1.le hy.2.le
  rw [Measure.map_congr he,Measure.map_id]

theorem sine_density_recover (μ : Measure ℝ) (hμ : ∀ᵐ y ∂μ, y ∈ Ioo (0:ℝ) Real.pi) :
    ((μ.withDensity sineDensity).withDensity fun y => (sineDensity y)⁻¹) = μ :=
  withDensity_inv_same sineDensity_meas (hμ.mono fun y hy =>
    (ENNReal.ofReal_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)

theorem sine_moment_ext (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ y ∂μ, y ∈ Ioo (0:ℝ) Real.pi) (hν : ∀ᵐ y ∂ν, y ∈ Ioo (0:ℝ) Real.pi)
    (h : ∀ n : ℕ, (∫ y, Real.sin ((n+1:ℕ)*y) ∂μ) = ∫ y, Real.sin ((n+1:ℕ)*y) ∂ν) :
    μ = ν := by
  have hm : sineCosMeasure μ = sineCosMeasure ν :=
    compact_moment_ext _ _ (sineCos_support μ) (sineCos_support ν) fun m => by
      rw [sineCos_moment μ hμ m,sineCos_moment ν hν m]
      exact trigMoment_eq μ ν h m 1
  have he := congrArg (Measure.map Real.arccos) hm
  rw [sineCos_recover μ hμ,sineCos_recover ν hν] at he
  have hh := congrArg (fun ν => ν.withDensity fun y => (sineDensity y)⁻¹) he
  rw [sine_density_recover μ hμ,sine_density_recover ν hν] at hh
  exact hh

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.sine_moment_ext
