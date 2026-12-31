import Actual.AtomicCLT
import Mathlib.Probability.Independence.InfinitePi
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory
variable {f : Point → ℝ} {s : Set Point}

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

end SHEClosed.Actual.Tight
