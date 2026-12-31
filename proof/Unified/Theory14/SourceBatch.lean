import Unified.Theory14.Axis
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Adapted from Actual RowLaw and RowCount at
0fab9adc54a82d28d8ccf9f74da9679beb8f42db. The intensity here is an
arbitrary sigma-finite measure on the original three coordinates. -/
open Filter Set MeasureTheory Unified.Stable ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Unified.Theory14.Source

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Point → ℝ} {s : Set Point}

def wave (x : ℝ) := Complex.exp (x * Complex.I)
theorem wave_cont : Continuous wave := by unfold wave; fun_prop
theorem wave_unit (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_integrable [IsFiniteMeasure P] {g : Ω → ℝ} (h : Measurable g) :
    Integrable (fun x => wave (g x)) P :=
  (integrable_const (1:ℝ)).mono' (wave_cont.measurable.comp h).aestronglyMeasurable
    (ae_of_all _ fun _ => (wave_unit _).le)

theorem wave_one (P : Measure Ω) {g : Ω → ℝ} (h : Measurable g) :
    charFun (P.map g) 1 = ∫ x, wave (g x) ∂P := by
  rw [charFun_apply_real,integral_map h.aemeasurable (by fun_prop)]
  simp only [Complex.ofReal_one,one_mul,wave]

theorem wave_product {E : Type} [MeasurableSpace E] (ν : ℕ → Measure E)
    [∀ n, IsProbabilityMeasure (ν n)] {g : ℕ → E → ℝ} (h : ∀ n, Measurable (g n)) (N : ℕ) :
    (∫ x, wave (∑ i ∈ Finset.range N, g i (x i)) ∂Measure.infinitePi ν) =
      ∏ i ∈ Finset.range N, (∫ u, wave (g i u) ∂ν i) := by
  let X := fun i (x : ℕ → E) => g i (x i)
  have hm (i) : Measurable (X i) := (h i).comp (measurable_pi_apply _)
  have hi : iIndepFun X (Measure.infinitePi ν) := iIndepFun_infinitePi h
  have hs : Measurable (fun x => ∑ i ∈ Finset.range N, X i x) :=
    Finset.measurable_fun_sum _ fun i _ => hm i
  change (∫ x, wave (∑ i ∈ Finset.range N, X i x) ∂Measure.infinitePi ν) = _
  rw [← wave_one _ hs,iIndepFun.charFun_map_fun_finsetSum_eq_prod (s:=Finset.range N)
      (fun i _ => (hm i).aemeasurable) (hi.restrict _),
    Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  change charFun ((Measure.infinitePi ν).map (g i ∘ (fun x => x i))) 1 = _
  rw [← Measure.map_map (h i) (measurable_pi_apply i),Measure.infinitePi_map_eval,wave_one _ (h i)]

theorem poisson_pgf (r : ℝ≥0) (z : ℂ) :
    (∫ n, z^n ∂poissonMeasure r) = Complex.exp (r * (z-1)) := by
  rw [integral_poissonMeasure]
  have he (n : ℕ) : (Real.exp (-r) * (r:ℝ)^n / n.factorial) • z^n =
      (Real.exp (-r):ℂ) * (((r:ℝ):ℂ) * z)^n / n.factorial := by
    rw [Complex.real_smul,mul_pow]
    push_cast
    ring
  simp_rw [he,mul_div_assoc]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp (((r:ℝ):ℂ)*z)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

abbrev Row := ℕ × (ℕ → Point)
def batch (ν : FiniteMeasure Point) : Measure Row :=
  (poissonMeasure ν.mass).prod (Measure.infinitePi fun _ : ℕ => (ν.normalize : Measure Point))

instance batch_prob (ν : FiniteMeasure Point) : IsProbabilityMeasure (batch ν) := by
  unfold batch
  infer_instance

def collect (f : Point → ℝ) (r : Row) := ∑ i ∈ Finset.range r.1, f (r.2 i)

theorem collect_meas (h : Measurable f) : Measurable (collect f) :=
  measurable_from_prod_countable_right fun n =>
    Finset.measurable_fun_sum (Finset.range n) fun i _ => h.comp (measurable_pi_apply i)

def cumulant (ν : Measure Point) (f : Point → ℝ) := ∫ z, wave (f z) - 1 ∂ν

theorem batch_exponent (ν : FiniteMeasure Point) (h : Measurable f) :
    (∫ r, wave (collect f r) ∂batch ν) = Complex.exp (cumulant ν f) := by
  let eta := (ν.normalize : Measure Point)
  have he (n : ℕ) : (∫ x, wave (collect f (n,x)) ∂Measure.infinitePi (fun _ : ℕ => eta)) =
      (∫ z, wave (f z) ∂eta)^n := by
    simpa only [collect,Finset.prod_const,Finset.card_range] using
      wave_product (fun _ => eta) (g:=fun _ => f) (fun _ => h) n
  rw [batch,integral_prod _ (wave_integrable (P:=batch ν) (collect_meas h))]
  change (∫ n, ∫ x, wave (collect f (n,x)) ∂Measure.infinitePi (fun _ : ℕ => eta) ∂poissonMeasure ν.mass) = _
  simp_rw [he]
  rw [poisson_pgf]
  congr 1
  have hm : (ν : Measure Point) = ν.mass • eta :=
    congrArg FiniteMeasure.toMeasure ν.self_eq_mass_smul_normalize
  rw [cumulant,hm,integral_smul_nnreal_measure,integral_sub (wave_integrable h) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  rfl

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

end Unified.Theory14.Source
