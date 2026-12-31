/- Adapted from Local18/PoleClock.lean at fe550e5f4 for all positive lags. -/
import Unified.Local17.PoleCost
import Unified.ResolveSemigroup
import Unified.HolderTrace

/-! Remove the energy stops for the actual Gaussian coefficient.
The moment constant here may depend on the initial mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified.Gaussian Unified.Regular Unified.Shift Unified.Mild Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local17.Poles
local notation "FM" => FiniteMeasure ℝ
universe v

variable {S : ℝ≥0} {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

def poleField (S : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (ε x : ℝ) :=
  integrand γ u (onTime S (MildKernel.φ ((S:ℝ)+ε) x))

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem clock_unstop {a : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (mh : PredictableField F H) (ht : ∀ n, IsStoppingTime F (τ n))
    (cov : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (S : WithTop ℝ≥0) ≤ τ n ω)
    {p : ℝ} {K : ℝ≥0∞} (bound : ∀ n,
      (∫⁻ ω, Tail.clock a 0 S (stopField (τ n) H) ω ^ p ∂P) ≤ K) :
    (∫⁻ ω, Tail.clock a 0 S H ω ^ p ∂P) ≤ K := by
  let Z := fun n ω => Tail.clock a 0 S (stopField (τ n) H) ω ^ p
  have mz (n : ℕ) : Measurable (Z n) :=
    (Tail.Pred.clock (F := F) (mh.stopField (ht n)) a 0 S).pow_const p
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) mz).trans
    (liminf_le_of_frequently_le (Eventually.of_forall bound).frequently))
  filter_upwards [cov] with ω hω
  have e : Tendsto (fun n => Z n ω) atTop (𝓝 (Tail.clock a 0 S H ω ^ p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    unfold Z
    congr 1
    unfold Tail.clock
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    have a : 0 < t.toNNReal := Real.toNNReal_pos.mpr h.1
    have b : (t.toNNReal : WithTop ℝ≥0) ≤ τ n ω := by
      refine le_trans ?_ hn
      exact WithTop.coe_le_coe.mpr ((Real.toNNReal_le_iff_le_coe).mpr h.2)
    simp only [stopField, ite_eq_left (And.intro a b)]
  exact e.liminf_eq.ge

theorem white_pole_clock (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) :
    (∫⁻ ω, Tail.clock 2 0 S (poleField S γ u ε x) ω ^ ((2/γ)/2) ∂P) < ∞ := by
  have h' := (white_start_iff.mp h).2
  have hg := h.admissible
  have pg : 0 < γ := by linarith [hg.1]
  obtain ⟨hq,H,hH,hH',_⟩ := white_exponents hg
  obtain ⟨C,hC,hc⟩ := white_cond_estimates.{v} (D := S) hg hS hH hH'
  obtain ⟨L,hL⟩ := exists_nat_gt (μ.mass:ℝ)
  obtain ⟨Z,hZ,hz⟩ := pole_cost (D := S) he hS (by norm_num : (1:ℝ) < 2)
    le_rfl (by norm_num) le_rfl hq hC L
  obtain ⟨τ, ht, _, fin, cov⟩ := event_stops h'.1.paths.predictable
    h'.1.paths.initial_measurable (by norm_num : (0:ℝ) ≤ 2) (square_budget h'.1)
    (B := univ) MeasurableSet.univ (by simp) S
  rw [cond_univ] at fin cov
  obtain ⟨K,hK,hk⟩ := pole_mass S he (by norm_num : (1:ℝ) ≤ 2) le_rfl
  have hf := MildKernel.good_onTime (T := S) (r := (S:ℝ)+ε)
    (lt_add_of_pos_right (S:ℝ) he) x
  have base := hk x
  simp only [smoothWeight, div_one] at base
  refine lt_of_le_of_lt (clock_unstop (a := 2) (predictable_integrand h.paths.predictable γ hf.1)
    ht cov ?_) (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
      (by linarith : 0 ≤ (2/γ)/2-1) hK.ne) hZ)
  intro n
  have hv : ValueBound P (τ n) (fun _ => μ) X u S 2 2 (2/γ) C := by
    simpa only [cond_univ] using
      (hc h'.1 (B := univ) MeasurableSet.univ (by simp) (ht n) (by simp)).1
  have cost := (hz h'.1.paths h'.2 Measure.AbsolutelyContinuous.rfl
    (ae_of_all _ fun _ => hL.le) (fin n) (ht n) hv) x
  simp only [smoothWeight, div_one] at cost
  exact (white_clock_bound h.paths.predictable (ht n) hf.1 pg hg.2 rfl S hK base).trans
    (mul_le_mul_right cost _)

end Unified.Local17.Poles

#check Unified.Local17.Poles.poleField
#print axioms Unified.Local17.Poles.poleField
#check Unified.Local17.Poles.clock_unstop
#print axioms Unified.Local17.Poles.clock_unstop
#check Unified.Local17.Poles.white_pole_clock
#print axioms Unified.Local17.Poles.white_pole_clock
