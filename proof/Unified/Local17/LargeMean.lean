import Unified.Local17.LargePrice

/-! A first moment and one deviation probability give a uniform
expectation estimate in the large narrow-mass region. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {D C u : ℝ} {m : ℕ} {μ : State}

theorem raw_price (hd : 4 ≤ D) (hz : 1 ≤ Z μ)
    (hu : u ∈ Icc (1/8:ℝ) (3/8)) (hm : m ∈ Icc 8 12) (ν : FM) :
    rawWeight u m ν ≤ weight Y Z u m μ * ((4/D)^8 * (1+moment ν 128/Y μ) +
      ((1+moment ν 128/Y μ) + (1+Z μ)^26 *
        (narrowTail (D*Z μ)).indicator (1 : FM → ℝ) ν)/(1+Z μ)) := by
  have y := yp μ
  have z := zn μ
  have w := tail_nonneg ν 1
  have a := tail_nonneg ν 128
  have eq : rawWeight u m ν = weight Y Z u m μ * ((moment ν 128 / Y μ) ^ u *
      ((1+Z μ)/(1+moment ν 1))^m) := by
    have := Real.rpow_pos_of_pos y u
    rw [rawWeight,weight,Real.div_rpow a y.le,div_pow]
    field_simp
  rw [eq]
  refine mul_le_mul_of_nonneg_left (large_ratio hd (div_nonneg a y.le) hz w hu hm ?_)
    (weight_pos yp zn u m μ).le
  by_cases h : ν ∈ narrowTail (D*Z μ)
  · exact Or.inl ⟨h,indicator_of_mem h _⟩
  · exact Or.inr ⟨lt_of_not_ge h,indicator_of_notMem h _⟩

theorem large_mean {p : Measure FM} [IsProbabilityMeasure p] (hd : 4 ≤ D) (hz : 1 ≤ Z μ)
    (hu : u ∈ Icc (1/8:ℝ) (3/8)) (hm : m ∈ Icc 8 12)
    (iy : Integrable (fun ν => moment ν 128) p)
    (mean : (∫ ν, moment ν 128 ∂p) ≤ D * Real.sqrt 128 * Y μ)
    (tail : (1+Z μ)^26 * p.real (narrowTail (D*Z μ)) ≤ C) :
    let B := 1+D*Real.sqrt 128
    (∫ ν, rawWeight u m ν ∂p) ≤ ((4/D)^8 * B + (B+C)/(1+Z μ)) * weight Y Z u m μ := by
  let A := narrowTail (D*Z μ)
  let F := fun ν : FM => 1+moment ν 128/Y μ
  let T := fun ν : FM => (1+Z μ)^26 * A.indicator (1 : FM → ℝ) ν
  have i : Integrable F p := (integrable_const (1:ℝ)).add (iy.div_const _)
  have j : Integrable T p := ((integrable_const (1:ℝ)).indicator (tail_meas _)).const_mul _
  have mi : (∫ ν, F ν ∂p) ≤ 1 + D * Real.sqrt 128 := by
    unfold F
    rw [integral_add (integrable_const _) (iy.div_const _),integral_div,integral_const,
      probReal_univ,one_smul]
    exact add_le_add le_rfl ((div_le_iff₀ (yp μ)).mpr mean)
  have mj : (∫ ν, T ν ∂p) ≤ C := by
    unfold T
    rw [integral_const_mul,integral_indicator_one (show MeasurableSet A from tail_meas _)]
    exact tail
  have l : Integrable (fun ν => weight Y Z u m μ *
      ((4/D)^8 * F ν + (F ν + T ν)/(1+Z μ))) p :=
    ((i.const_mul _).add ((i.add j).div_const _)).const_mul _
  have mw : Measurable (rawWeight u m) := by
    rw [← raw_restore (by linarith [hu.1] : 0 < u)]
    exact restore_meas (measurable_weight my mz u m)
  have iw : Integrable (rawWeight u m) p := by
    refine l.mono' mw.aestronglyMeasurable (ae_of_all _ fun ν => ?_)
    have y := tail_nonneg ν 128
    have z := tail_nonneg ν 1
    rw [Real.norm_of_nonneg (by unfold rawWeight; positivity : 0 ≤ rawWeight u m ν)]
    exact raw_price hd hz hu hm ν
  refine (integral_mono iw l (raw_price hd hz hu hm)).trans ?_
  have ij : Integrable (fun ν => F ν + T ν) p := i.add j
  rw [integral_const_mul,integral_add (i.const_mul _) (ij.div_const _),
    integral_const_mul,integral_div,integral_add i j,mul_comm (weight Y Z u m μ)]
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left mi (by positivity))
    (div_le_div_of_nonneg_right (add_le_add mi mj) (by linarith))) (weight_pos yp zn u m μ).le

end Unified.Local17.Physical

#check Unified.Local17.Physical.raw_price
#print axioms Unified.Local17.Physical.raw_price
#check Unified.Local17.Physical.large_mean
#print axioms Unified.Local17.Physical.large_mean
