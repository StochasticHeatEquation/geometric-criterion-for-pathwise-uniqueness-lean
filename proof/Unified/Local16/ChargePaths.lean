import Unified.Local16.CountSecond
import Unified.Local16.Left

/-! Path properties of the random charge of a finite predictable test. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Test

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (w : Test a F) {g : Ω × Point → ℝ}

theorem charge_zero (g : Ω × Point → ℝ) (ω : Ω) : w.charge g 0 ω = 0 := by
  have hz : intensity a (before 0) = 0 := by
    simpa [clockMass,before] using clockMass_zero a univ
  simp [charge,Measure.restrict_eq_zero.mpr hz]

theorem count_zero [F.IsComplete P] (D : MarkedPRM a P F) :
    ∀ᵐ ω ∂P, w.count D 0 ω = 0 := by
  have hz : intensity a (before 0) = 0 := by
    simpa [clockMass,before] using clockMass_zero a univ
  rw [w.count_eq D 0]
  filter_upwards [(D.value_ae w.simple 0).trans (D.process_zero w.pred w.simple.square)] with ω hw
  simp [mass,Measure.restrict_eq_zero.mpr hz,hw]

theorem charge_mono (hg : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ 1) (ω : Ω) :
    Monotone (fun t => w.charge g t ω) := by
  intro s t hst
  refine setIntegral_mono_set (section_int (w.weight_simple hg hb) ω).integrableOn
    (ae_of_all _ fun p => ?_) (Eventually.of_forall fun p hp => le_trans hp hst)
  change 0 ≤ w.weight g (ω,p)
  rcases w.binary (ω,p) with h|h <;> simp [weight,h,(Real.exp_pos _).le]

theorem charge_continuous (hg : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ 1) (ω : Ω) :
    Continuous (fun t => w.charge g t ω) := by
  let f := fun p => w.weight g (ω,p)
  have hi : Integrable f (intensity a) := section_int (w.weight_simple hg hb) ω
  rw [continuous_iff_continuousAt]
  intro t
  have he : Tendsto (fun r => ∫ p, (before r).indicator f p ∂intensity a)
      (𝓝 t) (𝓝 (∫ p, (before t).indicator f p ∂intensity a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
      (.of_forall fun r => (hi.indicator (before_meas r)).aestronglyMeasurable)
      (.of_forall fun r => ae_of_all _ fun p => ?_) hi.norm ?_
    · by_cases h : p ∈ before r <;> simp [h]
    · filter_upwards [no_fixed_time a t] with p hp
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hp with h|h
      · filter_upwards [lt_mem_nhds h] with r hr
        simp [before,h.le,le_of_lt hr]
      · filter_upwards [gt_mem_nhds h] with r hr
        simp [before,h.not_ge,not_le_of_gt hr]
  simpa only [ContinuousAt,charge,f,integral_indicator (before_meas _)] using he

theorem charge_predictable (hg : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ 1) (T : ℝ≥0) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => w.charge g (min p.1 T) p.2) := by
  let Z := fun r => w.charge g (min r T)
  have had : Adapted F Z := fun t =>
    (w.charge_adapted hg _).mono (F.mono (min_le_left ..)) le_rfl
  convert (upperLeft_pred had).ennreal_toReal using 1
  funext p
  rcases p with ⟨t,ω⟩
  change Z t ω = (upperLeft Z (t,ω)).toReal
  by_cases ht : 0 < t
  · have hc : Continuous (fun r => Z r ω) :=
      (w.charge_continuous hg hb ω).comp (continuous_id.min continuous_const)
    have hn := w.charge_mono hg hb ω (show 0 ≤ min t T from bot_le)
    simp only [w.charge_zero] at hn
    rw [upperLeft_eq hc.isCadlag ht, hc.continuousAt.continuousWithinAt.leftLim_eq,
      ENNReal.toReal_ofReal hn]
  · have ht' := le_antisymm (le_of_not_gt ht) bot_le
    simp [ht',Z,charge_zero,upperLeft]

end Unified.Local16.Test
