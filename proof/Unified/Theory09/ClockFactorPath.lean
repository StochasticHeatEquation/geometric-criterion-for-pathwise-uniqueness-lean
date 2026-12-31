import Unified.Theory09.ClockAdapted

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

variable {L R n : ℕ}


theorem clock_factor_path {Y : Trajectory} (hx : IsCadlag Y) (R : ℕ)
    {S : ℝ≥0} {p : ℝ → ℝ} {Q : ℝ≥0 → ℝ} {K : ℝ}
    (hi : IntegrableOn p (Ioc (0:ℝ) S)) (hb : (∫ x in Ioc (0:ℝ) S, |p x|) ≤ K)
    (he : ∀ t, multiplier p (min S t : ℝ≥0) * Q t = laplace R (Y (min S t))) :
    FactorPath (shortRate S p) (fun x => Q x.toNNReal) K := by
  have hu (r : ℝ) := short_bound S p hi r
  have hq (x : ℝ) : Q x.toNNReal = Real.exp (-clockPrimitive (shortRate S p) x) *
      laplace R (Y (min S x.toNNReal)) := by
    rw [← he x.toNNReal,short_integral,Real.exp_neg,multiplier,← mul_assoc,
      inv_mul_cancel₀ (Real.exp_pos _).ne',one_mul]
  refine ⟨fun r => (hu r).1,fun r => (hu r).2.trans hb,?_,?_⟩
  · intro s _
    have hv := clockPrimitive_bound (hu s).1 ((hu s).2.trans hb) le_rfl
    rw [hq,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos
      (show 0 < laplace R (Y (min S s.toNNReal)) from Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (laplace_le_one ..)).trans
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hv).1]))
  · intro s hs
    have hm : Tendsto (fun x : ℝ => min S x.toNNReal) (𝓝[≥] s) (𝓝[≥] (min S s.toNNReal)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.min
        continuous_real_toNNReal).continuousWithinAt.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx'
      exact min_le_min le_rfl (Real.toNNReal_mono hx')
    have hl : Continuous (laplace R) :=
      (pair_cont (show Gaussian.IsTest (test R) from test_smooth R)).neg.rexp
    have hv := (hl.tendsto _).comp
      (((isRightContinuous_iff_continuousWithinAt_Ici.mp hx.isRightContinuous) _).tendsto.comp hm)
    have hc : Continuous (clockPrimitive (shortRate S p)) := by
      have hg : clockPrimitive (shortRate S p) =
          (fun t : ℝ≥0 => clockPrimitive (shortRate S p) t) ∘ Real.toNNReal := by
        funext x
        simp only [Function.comp_apply,short_integral,Real.toNNReal_coe]
      rw [hg]
      exact (clockPrimitive_cont fun t => (hu t).1).comp continuous_real_toNNReal
    simp_rw [hq]
    exact ((hc.neg.rexp.tendsto _).mono_left nhdsWithin_le_nhds).mul hv

theorem weighted_short {S : ℝ≥0} {p Y : ℝ → ℝ} {Q : ℝ≥0 → ℝ}
    (he : ∀ t : ℝ≥0, multiplier p (min S t : ℝ≥0) * Q t = Y (min S t : ℝ≥0))
    (t : ℝ≥0) :
    (∫ r in Ioc (0:ℝ) t, Q r.toNNReal * (multiplier (shortRate S p) r * shortRate S p r)) =
      clockPrimitive (fun r => Y r * p r) (min S t : ℝ≥0) := by
  have hr := short_integral S (fun x => Y x * p x) t
  rw [Real.toNNReal_coe] at hr
  rw [← hr]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r h
  by_cases hs : r ≤ S
  · have hle := Real.toNNReal_le_iff_le_coe.mpr hs
    have he' := he r.toNNReal
    rw [min_eq_right hle,Real.coe_toNNReal _ h.1.le] at he'
    dsimp only
    rw [multiplier,short_integral,min_eq_right hle,Real.coe_toNNReal _ h.1.le,
      shortRate,shortRate,indicator_of_mem (show r ∈ Iic (S:ℝ) from hs),
      indicator_of_mem (show r ∈ Iic (S:ℝ) from hs),← he',multiplier]
    ring
  · simp [shortRate,hs]

end Unified.Theory09
