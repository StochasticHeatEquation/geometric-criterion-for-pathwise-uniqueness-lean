import Unified.DotTakeover.G04Laplace.G04MomentWindowR2
import Unified.FlowMeasurable
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {α γ q k C t : ℝ}

/-- Uniform q moment of every positive-lag state smoothing at every
deterministic positive interior time, including all deterministic grid
times. The same mass-sensitive small-time factor as the actual density
estimate is retained. No expectation of a pathwise supremum is needed. -/
theorem smoothed_window_mass (path : Paths.WeakData P F α μ X u)
    (smoothing : ∀ T, ∃ J, Operator P X T J ∧ SmoothedBound P μ J T k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ → ∀ s : ℝ, s ∈ Icc a₀ t →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X s.toNNReal ω) δ x)^q ∂P) ≤
        ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  let H := 1 + C*((t+1)^k + (t+1)^(k*(1-γ)))
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨(2*H)^q*(1+c^q),by positivity,?_⟩
  intro a₀ ha s hs δ hd hd' x
  have hsp : s ∈ Ioc 0 t := ⟨ha.trans_le hs.1,hs.2⟩
  obtain ⟨J,op,hbound⟩ := smoothing s.toNNReal
  have hd0 := Real.sqrt_pos.mpr hd
  have hd1 : Real.sqrt δ ≤ 1 := (Real.sqrt_le_sqrt hd').trans_eq (by simp)
  have hnorm := heat_norm_mass path hsp op hbound hk hg hg' hc hq hd0 hd1 x
  rw [Real.sq_sqrt hd.le] at hnorm
  have hmeas : Measurable (fun ω => HeatStart.evolve (X s.toNNReal ω) δ x) :=
    Absorption.joint_heat.comp (((path.adapted s.toNNReal).mono (F.le _) le_rfl).prodMk
      (measurable_const.prodMk measurable_const))
  have hq0 := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable,ENNReal.toReal_ofReal hq0.le] at hnorm
  simp only [Real.eNorm_of_nonneg (HeatStart.nonneg _ _ _)] at hnorm
  change _ ^ (1/q:ℝ) ≤ ENNReal.ofReal (H*(1+(μ.toMeasure.real univ*c)*s^(-(1/2:ℝ)))) at hnorm
  exact power_mass_window ha hs.1 hq0 hH (by positivity) (by unfold c; positivity) hnorm

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem stable_smoothed_window_mass (h : Stable.LocalWeakSolution D γ μ X u)
    (ht : 0 < t) (hq : 1 ≤ q) (hqα : q < a.val) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ → ∀ s : ℝ, s ∈ Icc a₀ t →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X s.toNNReal ω) δ x)^q ∂P) ≤
        ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  have ha0 := zero_lt_one.trans a.property.1
  have hg0 := (div_nonneg zero_le_one ha0.le).trans h.admissible.1
  have hmul := mul_lt_mul_of_pos_left h.admissible.2 ha0
  have hk : 0 < scaling a.val γ := div_pos (by linarith [a.property.2]) (by linarith)
  have hc : 0 ≤ jumpBound a γ q := ENNReal.toReal_nonneg
  exact smoothed_window_mass h.paths (stable_smoothed h hq hqα) hk hg0 h.admissible.2.le hc hq ht

theorem gaussian_smoothed_window_mass (h : Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < t) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ → ∀ s : ℝ, s ∈ Icc a₀ t →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X s.toNNReal ω) δ x)^q ∂P) ≤
        ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  have hk : 0 < scaling 2 γ := div_pos (by norm_num) (by linarith [h.admissible.2])
  exact smoothed_window_mass h.paths (gaussian_smoothed h hq) hk
    (le_trans (by norm_num) h.admissible.1) h.admissible.2.le ENNReal.toReal_nonneg hq ht

end SHEClosed.Actual
#print axioms SHEClosed.Actual.smoothed_window_mass
#print axioms SHEClosed.Actual.stable_smoothed_window_mass
#print axioms SHEClosed.Actual.gaussian_smoothed_window_mass
