import Actual.AtBirth
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] measure_borel measure_countable

variable {ν : Measure Point} {w : Point → ℝ}

theorem source_response (hw : Measurable w) (hi : Integrable (activeValue w 1 t) ν)
    (f : ℝ →ᵇ ℝ) : response (source hw hi) f t = finiteRead ν w (endTest true t f) := by
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z.1 ∈ Ioc 0 t
  · simp [source,signal,activeValue,block,endTest,cutoff,hz,hz.2]
  simp [source,signal,activeValue,block,endTest,cutoff,hz]

theorem source_left [SFinite ν] (hw : Measurable w) (hi : Integrable (activeValue w 1 t) ν)
    (f : ℝ →ᵇ ℝ) :
    (∫ x, density (source hw hi) t x * f x) = finiteRead ν w (endTest false t f) := by
  let N := source hw hi
  have hj := (instant_int N t).mul_bdd
    (f.continuous.measurable.comp N.site).aestronglyMeasurable
    (ae_of_all _ (fun _ => f.norm_coe_le_norm _))
  simp only [Function.comp_apply] at hj
  rw [eq_sub_of_add_eq (diagonal N f t),response,← integral_sub (signal_int N f t) hj]
  apply integral_congr_ae
  filter_upwards with z
  rcases lt_trichotomy z.1 t with hz|hz|hz
  · by_cases h : 0 < z.1 <;>
      simp [N,source,signal,instant,activeValue,block,endTest,cutoff,hz,hz.ne,hz.le,h]
  · simp [N,source,signal,instant,activeValue,block,endTest,cutoff,hz,mul_comm]
  simp [N,source,signal,instant,activeValue,block,endTest,cutoff,hz.not_ge,hz.not_gt,hz.ne']

theorem initial_cont (μ : FiniteMeasure ℝ) (hk : 0 < k) (f : ℝ →ᵇ ℝ) :
    Continuous (fun t : ℝ≥0 => response (initial μ hk) f t) := by
  let I := initial μ hk
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f‖ * ‖I.w x‖)
    (Eventually.of_forall fun _ => (signal_int I f _).1)
    (Eventually.of_forall fun _ => ae_of_all _ (signal_bound I f _))
    (I.finite.norm.const_mul _) (ae_of_all _ fun x => ?_)
  have h : Continuous (fun r : ℝ≥0 => Mild.heat f r x * I.w x) :=
    ((Mild.heat_cont f).comp (NNReal.continuous_coe.prodMk continuous_const)).mul continuous_const
  simpa [signal,I,initial] using h.tendsto t

theorem initial_test (μ : FiniteMeasure ℝ) (hk : 0 < k) (t : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    response (initial μ hk) f t = ∫ x, HeatStart.evolve μ (t+1/(k:ℝ)) x * f x := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · subst t
    simp [response,signal,initial,mul_comm]
  rw [← no_diagonal (initial μ hk) f (ae_of_all _ fun _ => ht.ne)]
  simp_rw [initial_heat μ hk (NNReal.coe_pos.mpr ht)]

end SHEClosed.Actual.Slice
