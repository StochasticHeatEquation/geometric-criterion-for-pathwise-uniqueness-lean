import Actual.RowLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory
variable {f : Point → ℝ} {s : Set Point}

theorem identify_count [IsFiniteMeasure P] {Y : Ω → ℕ} (hy : Measurable Y) {r : ℝ≥0}
    (he : ∀ t : ℝ, (∫ ω, wave (t * Y ω) ∂P) =
      Complex.exp (r * (wave t-1))) :
    P.map Y = poissonMeasure r := by
  have emb : MeasurableEmbedding (fun n : ℕ => (n : ℝ)) :=
    ⟨Nat.cast_injective,measurable_of_countable _,fun _ _ => (Set.to_countable _).image _ |>.measurableSet⟩
  apply emb.map_injective
  apply Measure.ext_of_charFun
  funext t
  rw [Measure.map_map emb.measurable hy,charFun_map_cast_poissonMeasure,charFun_apply_real,
    integral_map (emb.measurable.comp hy).aemeasurable (by fun_prop)]
  simpa only [wave,Function.comp_apply,Complex.ofReal_mul] using he t

theorem cumulant_indicator (ν : Measure Point) (hs : MeasurableSet s) (c : ℝ) :
    cumulant ν (s.indicator (fun _ => c)) = ν.real s * (wave c - 1) := by
  have he : (fun z => wave (s.indicator (fun _ => c) z) - 1) =
      s.indicator (fun _ => wave c - 1) := by
    funext z
    by_cases hz : z ∈ s <;> simp [hz,wave_zero]
  rw [cumulant,he,integral_indicator hs,setIntegral_const,Complex.real_smul]

def hits (s : Set Point) (r : Row) : ℕ :=
  ∑ i ∈ Finset.range r.1, s.indicator (fun _ => (1:ℕ)) (r.2 i)

theorem hits_meas (hs : MeasurableSet s) : Measurable (hits s) :=
  measurable_from_prod_countable_right fun n =>
    Finset.measurable_fun_sum (Finset.range n) fun i _ =>
      (measurable_const.indicator hs).comp (measurable_pi_apply i)

theorem hits_scale (s : Set Point) (c : ℝ) (r : Row) :
    c * hits s r = collect (s.indicator (fun _ => c)) r := by
  rw [hits,collect,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : r.2 i ∈ s <;> simp [h]

theorem hits_law (ν : FiniteMeasure Point) (hs : MeasurableSet s) :
    (batch ν).map (hits s) = poissonMeasure (ν s) := by
  apply identify_count (hits_meas hs)
  intro t
  simp_rw [hits_scale]
  rw [batch_exponent ν (measurable_const.indicator hs),cumulant_indicator _ hs]
  rfl

theorem hits_le (ν : FiniteMeasure Point) (hs : MeasurableSet s) :
    batch ν {r | hits s r ≠ 0} ≤ (ν : Measure Point) s := by
  have he : batch ν {r | hits s r = 0} = ENNReal.ofReal (Real.exp (-(ν s:ℝ))) := by
    rw [show {r | hits s r = 0} = hits s ⁻¹' {0} from rfl,
      ← Measure.map_apply (hits_meas hs) (measurableSet_singleton 0),hits_law ν hs,poissonMeasure_singleton]
    simp
  rw [show {r | hits s r ≠ 0} = {r | hits s r = 0}ᶜ from rfl,
    measure_compl (show MeasurableSet {r | hits s r = 0} from (hits_meas hs) (measurableSet_singleton 0)) (measure_ne_top _ _),he,measure_univ]
  apply tsub_le_iff_right.mpr
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ν:Measure Point) s),
    ← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.one_le_ofReal]
  change 1 ≤ (ν s:ℝ) + _
  linarith [Real.add_one_le_exp (-(ν s:ℝ))]

end SHEClosed.Actual.Tight
