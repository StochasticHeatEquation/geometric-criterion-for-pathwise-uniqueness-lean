import Unified.Local18.HeatNoDown
import Unified.MildSemigroup

/-! r2354 nonnegative-heat-jumps. Recover the measure order by taking
the heat lag down to zero, without fixing one smoothing scale.
The bounded continuous criterion is Actual/MeasureOrder, 0fab9adc. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18.Jumps
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {t s T : ℝ≥0} {Y : Clock.Trajectory}

open Gaussian Mild

theorem measure_order_test {μ ν : FiniteMeasure ℝ}
    (h : ∀ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) :
    μ.toMeasure ≤ ν.toMeasure := by
  apply Measure.le_iff.mpr
  intro A hA
  by_contra! ht
  obtain ⟨K,hK,hc,hk⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) ht
  obtain ⟨U,hu,ho,hlt⟩ := Measure.OuterRegular.outerRegular hA _ hk
  obtain ⟨g,hg,hg',hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hc ho (hK.trans hu)
  let f : ℝ →ᵇ ℝ := (⟨g,hasCompactSupport_def.mpr hg'⟩ : CompactlySupportedContinuousMap ℝ ℝ).toBoundedContinuousFunction
  have h0 (x) : 0 ≤ f x := (hb.2 x).1
  have h1 (x) : K.indicator (fun _ => (1:ℝ)) x ≤ f x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hg hx).ge
    rw [indicator_of_notMem hx]
    exact h0 x
  have h2 (x) : f x ≤ U.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hb.2 x).2
    rw [indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport (mt (@hb.1 x) hx)).le
  have he := (integral_mono ((integrable_const _).indicator hc.measurableSet)
    (f.integrable μ.toMeasure) h1).trans ((h f h0).trans
    (integral_mono (f.integrable ν.toMeasure) ((integrable_const _).indicator ho.measurableSet) h2))
  rw [integral_indicator hc.measurableSet,integral_indicator ho.measurableSet,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    measureReal_def,measureReal_def,ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at he
  exact hlt.not_ge he


theorem order_of_heat {η ν : FM} (h : ∀ r : ℝ, 0 < r → ∀ x, evolve η r x ≤ evolve ν r x) :
    η.toMeasure ≤ ν.toMeasure := by
  apply measure_order_test
  intro f hf
  have hi (m : FM) {r : ℝ} (hr : 0 < r) : Integrable (fun x => evolve m r x * f x) :=
    (HeatStart.integrable m hr).mul_bdd f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  have zero (m : FM) : Tendsto (fun r => pair m (heat f r)) (𝓝[>] (0:ℝ)) (𝓝 (pair m f)) := by
    have e : heat f 0 = f := funext (heat_zero f)
    exact e ▸ (pair_heat_cont m f).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  refine le_of_tendsto_of_tendsto (zero η) (zero ν) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← pair_heat η f hr,← pair_heat ν f hr]
  exact integral_mono (hi η hr) (hi ν hr) fun x =>
    mul_le_mul_of_nonneg_right (h r hr x) (hf x)

def StateOrder (Y : Clock.Trajectory) : Prop :=
  ∀ s : ℝ≥0, 0 < s → (Function.leftLim Y s).toMeasure ≤ (Y s).toMeasure

theorem state_order (h : HeatJumps Y) : StateOrder Y :=
  fun s hs => order_of_heat (h s hs)

theorem continuous_order (h : Continuous Y) : StateOrder Y := by
  intro s hs
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  rw [leftLim_eq_of_tendsto ((h.tendsto s).mono_left nhdsWithin_le_nhds)]

theorem marked_order [F.IsComplete P] {b : Stable.Index} {D : Stable.MarkedPRM b P F} {γ : ℝ}
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (eq : ∀ f, IsTest f → Stable.LocalIdentity D γ μ X u f) :
    ∀ᵐ ω ∂P, StateOrder (fun s => X s ω) :=
  (jump_heat_jumps_of_equation hc (testLaw_of_local eq)).mono fun _ hw => state_order hw

end Unified.Local18.Jumps
