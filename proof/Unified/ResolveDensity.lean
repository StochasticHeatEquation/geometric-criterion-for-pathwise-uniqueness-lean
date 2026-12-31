import Unified.ResolveProbe

/-! Space averages under a finite occupation law. The law is concentrated
on measures admitting a continuous density. The earlier state may be singular. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Shift

def value (μ : State) (x : ℝ) : ℝ := recoveredProfile μ x

theorem val_nonneg (μ : State) (x : ℝ) : 0 ≤ value μ x := NNReal.coe_nonneg _

theorem meas_value : Measurable (Function.uncurry value) := by
  have he : Continuous (fun z : C(ℝ,ℝ≥0) × ℝ => (z.1 z.2 : ℝ)) := by fun_prop
  exact he.measurable.comp ((measurable_recover.comp measurable_fst).prodMk measurable_snd)

theorem meas_at (x : ℝ) : Measurable (fun μ => value μ x) :=
  meas_value.comp (measurable_id.prodMk measurable_const)

structure Envelope (P : Law) (q C : ℝ) : Prop where
  reg : ∀ᵐ μ ∂P, μ ∈ regularMeasures
  nonneg : 0 ≤ C
  control : ∀ᵐ x : ℝ ∂volume, Integrable (fun μ => 1+value μ x ^ q) P ∧
    (∫ μ, 1+value μ x ^ q ∂P) ≤ C

variable {P : Law} [IsFiniteMeasure P] {q C a : ℝ}

theorem le_envelope {x : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (ha' : a ≤ q) :
    x ^ a ≤ 1 + x ^ q := by
  rcases le_total x 1 with h|h
  · exact (rpow_le_one hx h ha.le).trans (le_add_of_nonneg_right (rpow_nonneg hx _))
  exact (rpow_le_rpow_of_exponent_le h ha').trans (le_add_of_nonneg_left zero_le_one)

def spatial (P : Law) (g : Probe) (a : ℝ) (x : ℝ) :=
  ∫ μ, g.test μ * value μ x ^ a ∂P

theorem spatial_nonneg (P : Law) (g : Probe) (a x : ℝ) : 0 ≤ spatial P g a x :=
  integral_nonneg fun _ => mul_nonneg (g.positive _) (rpow_nonneg (val_nonneg _ _) _)

theorem weighted_measurable (g : Probe) (a : ℝ) :
    Measurable (fun z : State × ℝ => g.test z.1 * value z.1 z.2 ^ a) :=
  (g.measurable.comp measurable_fst).mul (meas_value.pow_const _)

theorem weighted_le (g : Probe) (μ : State) (x : ℝ) (ha : 0 < a) (ha' : a ≤ q) :
    g.test μ * value μ x ^ a ≤ 1+value μ x ^ q :=
  (mul_le_of_le_one_left (rpow_nonneg (val_nonneg _ _) _) (g.bound μ)).trans
    (le_envelope (val_nonneg _ _) ha ha')

omit [IsFiniteMeasure P] in
theorem Envelope.weighted (h : Envelope P q C) (g : Probe) (ha : 0 < a) (ha' : a ≤ q) :
    ∀ᵐ x : ℝ ∂volume, Integrable (fun μ => g.test μ * value μ x ^ a) P ∧
      spatial P g a x ≤ C := by
  filter_upwards [h.control] with x hx
  have hb := fun μ => weighted_le g μ x ha ha'
  have hi := hx.1.mono_nonneg
    ((g.measurable.mul ((meas_at x).pow_const a)).aestronglyMeasurable)
    (ae_of_all _ fun μ => mul_nonneg (g.positive μ) (rpow_nonneg (val_nonneg μ x) a))
    (ae_of_all _ hb)
  exact ⟨hi,(integral_mono hi hx.1 hb).trans hx.2⟩

def rate (P : Law) (g k : Probe) (a : ℝ) := ∫ x, k.f x * spatial P g a x

theorem Envelope.integrable_rate (h : Envelope P q C) (g k : Probe) (ha : 0 < a) (ha' : a ≤ q) :
    Integrable (fun x => k.f x * spatial P g a x) := by
  have hm : Measurable (spatial P g a) :=
    ((weighted_measurable g a).stronglyMeasurable.integral_prod_left' (μ:=P)).measurable
  apply (k.int.mul_const C).mono_nonneg (k.f.continuous.measurable.mul hm).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (k.pos _) (spatial_nonneg ..))
  filter_upwards [h.weighted g ha ha'] with x hx
  exact mul_le_mul_of_nonneg_left hx.2 (k.pos x)

theorem Envelope.rate_le (h : Envelope P q C) (g k : Probe) (ha : 0 < a) (ha' : a ≤ q) :
    rate P g k a ≤ C*k.mass := by
  rw [mul_comm,Probe.mass,← integral_mul_const]
  apply integral_mono_ae (h.integrable_rate g k ha ha') (k.int.mul_const _)
  filter_upwards [h.weighted g ha ha'] with x hx
  exact mul_le_mul_of_nonneg_left hx.2 (k.pos x)

theorem pair_density (k : Probe) {μ : State} (h : μ ∈ regularMeasures) :
    Gaussian.pair μ k.f = ∫ x, k.f x * value μ x := by
  rw [Gaussian.pair,recover_spec h,Paths.densityMeasure,
    integral_withDensity_eq_integral_smul (recoveredProfile μ).continuous.measurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [NNReal.smul_def,smul_eq_mul,mul_comm]
  rfl

theorem Envelope.linear (h : Envelope P q C) (hq : 1 ≤ q) (g k : Probe) :
    Integrable (fun μ => g.test μ * Gaussian.pair μ k.f) P ∧
    (∫ μ, g.test μ * Gaussian.pair μ k.f ∂P) = rate P g k 1 := by
  let f := fun μ x => k.f x * (g.test μ * value μ x ^ (1:ℝ))
  have hm : Measurable (Function.uncurry f) :=
    (k.f.continuous.measurable.comp measurable_snd).mul (weighted_measurable g 1)
  have hi : Integrable (Function.uncurry f) (P.prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [h.weighted g zero_lt_one hq] with x hx
      exact hx.1.const_mul (k.f x)
    apply (h.integrable_rate g k zero_lt_one hq).congr
    filter_upwards with x
    dsimp only [Function.uncurry,f,spatial]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun μ =>
      (Real.norm_of_nonneg (mul_nonneg (k.pos _) (mul_nonneg (g.positive _)
        (rpow_nonneg (val_nonneg _ _) _)))).symm)
  have he : (fun μ => g.test μ * Gaussian.pair μ k.f) =ᵐ[P] (fun μ => ∫ x, f μ x) := by
    filter_upwards [h.reg] with μ hμ
    rw [pair_density k hμ,← integral_const_mul]
    simp only [f,rpow_one,mul_left_comm (g.test μ)]
  refine ⟨hi.integral_prod_left.congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_integral_swap hi]
  simp only [rate,spatial,f,integral_const_mul]

end Unified.Resolve
