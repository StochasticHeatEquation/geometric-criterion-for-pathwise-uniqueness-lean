import Unified.Local16.ScaledSiteRegular

/-! The physical site test in zoom-boundary-hits-proof, lines 46–55.
One rate works for all horizons, configurations, and starts. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace Unified.Local16
open Shift Local17.Physical Local18

universe v
variable {K : Law} {α γ b B : ℝ}

theorem site_zero_meas (x : ℝ) : MeasurableSet {ν : FM | readProfile ν x = 0} :=
  measurableSet_eq_fun ((ContinuousMap.measurable_eval x).comp measurable_recover)
    measurable_const

/-- The event identity itself requires no positivity of the initial heat value. -/
theorem scaled_site_zero_event (actual : actualLaw.{v} K α γ) (hb : 0 < b)
    (ξ : FM) (x : ℝ) :
    (K b.toNNReal ξ).real {ν | readProfile ν x = 0} =
      (K 1 (focus b (powerIndex α γ) x ξ)).real badSite := by
  have scale := actual_scaling actual b b x hb hb.le le_rfl ξ
  rw [div_self hb.ne',Real.toNNReal_one] at scale
  have hm : MeasurableSet badSite := site_zero_meas 0
  rw [← scale,map_measureReal_apply (focus_meas _ _ _) hm]
  apply measureReal_congr
  filter_upwards [actual_regular_at actual ξ (Real.toNNReal_pos.mpr hb)] with ν hr
  change readProfile ν x = 0 ↔ readProfile (focus b (powerIndex α γ) x ν) 0 = 0
  have hc := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb (-(powerIndex α γ)))
  rw [scaled_site_read hb _ _ hr,mul_eq_zero,or_iff_right hc.ne']

theorem scaled_site_zero_law (actual : actualLaw.{v} K α γ)
    (hg : 0 ≤ γ) (hg' : γ < 1) (hB : 0 ≤ B)
    (bands : positiveBands (K 1) (powerIndex α γ) γ B)
    (hb : 0 < b) (ξ : FM) (x : ℝ) (hp : 0 < HeatStart.evolve ξ b x) :
    (K b.toNNReal ξ).real {ν | readProfile ν x = 0} ≤
      2 * Real.exp (-bandRate B * (HeatStart.evolve ξ b x / b ^ powerIndex α γ) ^ (1 - γ)) := by
  let k := powerIndex α γ
  let μ := focus b k x ξ
  letI : IsMarkovKernel (K 1) := atStart.markov (actual_states actual).1 1
  have he : HeatStart.evolve μ 1 0 = HeatStart.evolve ξ b x / b ^ k :=
    scaled_site_mean hb k x ξ
  have hw : 0 < HeatStart.evolve μ 1 0 := by
    rw [he]
    exact div_pos hp (Real.rpow_pos_of_pos hb _)
  have hn : μ ≠ 0 := by
    intro h
    rw [h] at hw
    change 0 < ∫ y, SheTheorem.heatKernel 1 (0-y) ∂(0 : Measure ℝ) at hw
    rw [integral_zero_measure] at hw
    exact (lt_irrefl _ hw)
  have h := site_descent bands hn (actual_regular_at actual μ zero_lt_one) hB hg hg' hw
  rw [he] at h
  rw [scaled_site_zero_event actual hb]
  exact h

/-- The two inputs hs and full for many_pair_real_event, with Q = K b.
The zero event is definitionally Local18.zeroAtSite when that module is loaded. -/
theorem scaled_site_finite (actual : actualLaw.{v} K α γ)
    (hg : 0 ≤ γ) (hg' : γ < 1) (hB : 0 ≤ B)
    (bands : positiveBands (K 1) (powerIndex α γ) γ B)
    (hb : 0 < b) {m : ℕ} (x : Fin m → ℝ) (O : Set FM)
    (hp : ∀ ξ ∈ O, ∀ i, 0 < HeatStart.evolve ξ b (x i)) :
    (∀ ξ ∈ O, ∀ i, (K b.toNNReal ξ).real {ν | readProfile ν (x i) = 0} ≤
      2 * Real.exp (-bandRate B * (HeatStart.evolve ξ b (x i) / b ^ powerIndex α γ) ^ (1 - γ))) ∧
    (∀ ξ ∈ O, ∀ᵐ ν ∂K b.toNNReal ξ, ν ∈ regularMeasures) :=
  ⟨fun ξ hξ i => scaled_site_zero_law actual hg hg' hB bands hb ξ (x i) (hp ξ hξ i),
    fun ξ _ => actual_regular_at actual ξ (Real.toNNReal_pos.mpr hb)⟩

/-- Close the band input using the actual laws before choosing any finite family. -/
theorem actual_scaled_sites (actual : actualLaw.{v} K α γ) :
    ∃ B : ℝ, 0 ≤ B ∧ 0 < bandRate B ∧
      ∀ b : ℝ, 0 < b → ∀ (m : ℕ) (x : Fin m → ℝ) (O : Set FM),
      (∀ ξ ∈ O, ∀ i, 0 < HeatStart.evolve ξ b (x i)) →
      (∀ ξ ∈ O, ∀ i, (K b.toNNReal ξ).real {ν | readProfile ν (x i) = 0} ≤
        2 * Real.exp (-bandRate B * (HeatStart.evolve ξ b (x i) / b ^ powerIndex α γ) ^ (1 - γ))) ∧
      (∀ ξ ∈ O, ∀ᵐ ν ∂K b.toNNReal ξ, ν ∈ regularMeasures) := by
  obtain ⟨B,hB,bands⟩ := actual_positive_bands actual
  obtain ⟨hg,hg'⟩ := actual_band_exponents actual
  exact ⟨B,hB,bandRate_pos hB,fun _ hb _ x O hp =>
    scaled_site_finite actual hg hg' hB bands hb x O hp⟩

end Unified.Local16
