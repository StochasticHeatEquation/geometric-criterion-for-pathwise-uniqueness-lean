import Unified.DotTakeover.G04Laplace.G04ForwardZeroIntegralR3
import Unified.DotTakeover.G04Laplace.G04DualZeroIntegralR4
import Unified.DotTakeover.G04Laplace.G04SmoothedMomentR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {ν₀ : FiniteMeasure ℝ} {R T : ℝ≥0} {q : ℝ}

structure WindowMoments (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (R T : ℝ≥0) (q K : ℝ) : Prop where
  pred : ∀ᵐ p ∂(volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))).prod volume,
    (∫⁻ ω, (u p.1.toNNReal ω p.2:ℝ≥0∞)^q ∂P) ≤ ENNReal.ofReal K
  smooth : ∀ t : ℝ≥0, t ∈ Icc (R-T) R → ∀ δ : ℝ, δ ∈ Ioc (0:ℝ) 1 → ∀ x : ℝ,
    (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X t ω) δ x)^q ∂P) ≤ ENNReal.ofReal K

theorem combine_window_moments {Kp Ks a₀ : ℝ} (hp : 0 ≤ Kp) (hs : 0 ≤ Ks) (ha : 0 < a₀)
    (haT : a₀ ≤ ((R-T:ℝ≥0):ℝ))
    (hpred : ∀ᵐ p ∂(volume.restrict (Icc a₀ (R:ℝ))).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2:ℝ≥0∞)^q ∂P) ≤
        ENNReal.ofReal (Kp*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)))
    (hsm : ∀ s : ℝ, s ∈ Icc a₀ (R:ℝ) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X s.toNNReal ω) δ x)^q ∂P) ≤
        ENNReal.ofReal (Ks*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q))) :
    WindowMoments P X u R T q ((Kp+Ks)*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)) := by
  have hfactor : 0 ≤ 1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q := by positivity
  refine ⟨?_,?_⟩
  · have hle : (volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))).prod volume ≤
        (volume.restrict (Icc a₀ (R:ℝ))).prod volume :=
      Measure.prod_mono (μ:=volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))) (ν:=(volume:Measure ℝ))
      (Measure.restrict_mono (Icc_subset_Icc_left haT) le_rfl) le_rfl
    filter_upwards [ae_mono hle hpred] with p hp'
    exact hp'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) hfactor))
  · intro s hst δ hd x
    have hsr : (s:ℝ) ∈ Icc a₀ (R:ℝ) := ⟨haT.trans (NNReal.coe_le_coe.mpr hst.1),NNReal.coe_le_coe.mpr hst.2⟩
    have hh := hsm (s:ℝ) hsr δ hd.1 hd.2 x
    rw [Real.toNNReal_coe] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) hfactor))

variable [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ}

theorem stable_actual_window_moments {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (hR : 0 < R) (hq1 : 1 ≤ q) (hqα : q < a.val) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ ((R-T:ℝ≥0):ℝ) →
      WindowMoments P X u R T q (K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)) := by
  obtain ⟨Kp,hp,hpred⟩ := SHEClosed.Actual.stable_predictable_window_mass hx (NNReal.coe_pos.mpr hR) hq1 hqα
  obtain ⟨Ks,hs,hsm⟩ := SHEClosed.Actual.stable_smoothed_window_mass hx (NNReal.coe_pos.mpr hR) hq1 hqα
  exact ⟨Kp+Ks,add_nonneg hp hs,fun a₀ ha₀ haT =>
    combine_window_moments hp hs ha₀ haT (hpred a₀ ha₀) (hsm a₀ ha₀)⟩

theorem gaussian_actual_window_moments {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (hR : 0 < R) (hq1 : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ ((R-T:ℝ≥0):ℝ) →
      WindowMoments P X u R T q (K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)) := by
  obtain ⟨Kp,hp,hpred⟩ := SHEClosed.Actual.gaussian_predictable_window_mass hx (NNReal.coe_pos.mpr hR) hq1
  obtain ⟨Ks,hs,hsm⟩ := SHEClosed.Actual.gaussian_smoothed_window_mass hx (NNReal.coe_pos.mpr hR) hq1
  exact ⟨Kp+Ks,add_nonneg hp hs,fun a₀ ha₀ haT =>
    combine_window_moments hp hs ha₀ haT (hpred a₀ ha₀) (hsm a₀ ha₀)⟩

end G04.Dual.Grid
#print axioms G04.Dual.Grid.combine_window_moments
#print axioms G04.Dual.Grid.stable_actual_window_moments
#print axioms G04.Dual.Grid.gaussian_actual_window_moments
