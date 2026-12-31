import Unified.Theory02.WeakTwoCenter
import MeasureInputs

open MeasureTheory Set Unified SheTheorem ProbabilityTheory
open SHEClosed.Joint CriticalGeometry
open scoped NNReal ENNReal

namespace SHEUnified.K4
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {Φ : FiniteMeasure ℝ → ℝ}
    {K : ℝ≥0 → Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)} {k ρ T : ℝ}

/-- Only the slice m = 8 of the wider spectral estimate is used.
The five constants can even depend on the exponent separately. -/
theorem spectral_five_weights
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K k ρ d p c) :
    ∃ A : ℝ, fiveWeights K k ρ A := by
  obtain ⟨a,ha⟩ := wider 128 le_rfl (1/4) (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := wider 128 le_rfl (1/2) (by norm_num) (by norm_num)
  obtain ⟨c,hc⟩ := wider 256 (by norm_num) (1/4) (by norm_num) (by norm_num)
  obtain ⟨d,hd⟩ := wider 256 (by norm_num) (3/4) (by norm_num) le_rfl
  obtain ⟨e,he⟩ := wider 256 (by norm_num) (254/1020) (by norm_num) (by norm_num)
  let A := max 0 (max (max a b) (max c (max d e)))
  have raise {D p B : ℝ} (h : unitWeight K k ρ D p B) (le : B ≤ A) :
      unitWeight K k ρ D p A := by
    intro s hs us ν
    exact (h s hs us ν).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le (by positivity))
      (add_nonneg (wideNonneg ν _) (by
        have h₁ := heatMomentNonneg ν 1
        have hD := heatMomentNonneg ν D
        unfold powerWeight
        positivity)))
  refine ⟨A, le_max_left _ _, raise ha ?_, raise hb ?_, raise hc ?_, raise hd ?_, raise he ?_⟩
  all_goals simp [A, le_max_iff]

/-- Fixed-time null sets suffice. The same constant zero works at every
scale and for every pair, without a pathwise exceptional set in time. -/
theorem zero_two_center_moment (mass : massInput P 0 X) (ht : 0 < T)
    (hz : Φ 0 = 0) : twoCentreInput P Φ X k ρ T := by
  intro l r
  refine ⟨0, le_rfl, ?_⟩
  intro h _ hh x _ y _ _
  obtain ⟨hi,hu⟩ := mass (T-h) (by linarith only [ht, hh])
  have hn : 0 ≤ (fun w => (X (T-h).toNNReal w : Measure ℝ).real univ) :=
    fun _ => measureReal_nonneg
  have hm := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm (by simpa using hu) (integral_nonneg hn))
  have hx : ∀ᵐ w ∂P, X (T-h).toNNReal w = 0 := by
    filter_upwards [hm] with w hw
    apply Subtype.ext
    change (X (T-h).toNNReal w : Measure ℝ) = 0
    exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hw)
  have hzoom : zoomState 0 h k x = 0 := focusZero h k x
  calc
    _ = ∫⁻ _w, (0 : ℝ≥0∞) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hx] with w hw
      simp [boundaryDensity, atZoom, hw, hzoom, hz]
    _ ≤ _ := by simp

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {μ : FiniteMeasure ℝ} {u : Paths.Field Ω}
    {α γ D θ : ℝ}

set_option maxHeartbeats 1000000 in
/-- The original kernel, exponent and eigenfunction are fixed before
specializing the spectral hypotheses. The start may be the zero measure. -/
theorem two_center_moment
    (sol : (∃ (W : WhiteNoise P F) (w : Gaussian.WeakSolution W γ μ X u),
        α = 2 ∧ K = Shift.whiteKernel.{v} w.admissible) ∨
      (∃ (δ : Stable.Index) (N : Stable.MarkedPRM δ P F)
        (w : Stable.LocalWeakSolution N γ μ X u),
        α = δ.val ∧ K = Shift.jumpKernel.{v} (b := δ) w.admissible))
    (ht : 0 < T) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (mf : Measurable Φ) (hz : Φ 0 = 0) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν) :
    ∀ l r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ T/2 →
      ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≠ y →
        (∫⁻ w, boundaryDensity Φ X (scaling α γ) ρ T h w x *
          boundaryDensity Φ X (scaling α γ) ρ T h w y ∂P) ≤
          ENNReal.ofReal (C * (min (max h (|x-y|^2)) 1) ^ (-ρ)) := by
  apply Unified.Theory02.two_center_boundary_density.mp
  by_cases hμ : μ = 0
  · subst μ
    apply zero_two_center_moment _ ht hz
    rcases sol with ⟨W,w,_,_⟩ | ⟨δ,N,w,_,_⟩
    · exact (gaussianMassVariation w).1
    · exact (stableMassVariation w).1
  obtain ⟨A,hw⟩ := spectral_five_weights wider
  have half := eigen (1/2) (by norm_num) (by norm_num)
  rcases sol with ⟨W,w,rfl,rfl⟩ | ⟨δ,N,w,rfl,rfl⟩
  · exact Unified.Theory02.weak_two_center_moment_white w hμ ht hr hr' mf dom hθ reg hw half
  · exact Unified.Theory02.weak_two_center_moment_jump w hμ ht hr hr' mf dom hθ reg hw half

end SHEUnified.K4
