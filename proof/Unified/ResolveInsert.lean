import Unified.ResolveRemove

/-! Approximating a positive point insertion by an ordinary heat probe.
Only the occupation laws require densities. -/
open MeasureTheory Set Filter Real SheTheorem
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Shift Shift.Endpoint

variable {P Q : Law} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {j q C η S d z : ℝ} (g : Probe) (x : ℝ)

def Probe.spike (hz : 0 ≤ z) (n : ℕ) : Probe where
  f := g.f + z • BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => heatKernel (lag n) (x-y))
    ((continuous_heatKernel (lag_mem n).1).comp (continuous_const.sub continuous_id))
    (heatKernel (lag n) 0) (fun y => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero (lag_mem n).1 _)
  pos y := add_nonneg (g.pos y) (mul_nonneg hz (heatKernel_nonneg _ _))
  int := g.int.add ((integrable_heatKernel_sub (lag_mem n).1 x).const_mul z)

theorem Probe.mass_spike (hz : 0 ≤ z) (n : ℕ) : (g.spike x hz n).mass = g.mass + z := by
  change (∫ y, g.f y + z * heatKernel (lag n) (x-y)) = _
  rw [integral_add g.int ((integrable_heatKernel_sub (lag_mem n).1 x).const_mul _),
    integral_const_mul, integral_heatKernel_sub (lag_mem n).1, mul_one]
  rfl

def offset (P : Law) (g : Probe) (x z : ℝ) :=
  ∫ μ, g.test μ * (exp (-(value μ x*z))-1) ∂P

theorem spike_limit (hP : Envelope P q C) (hz : 0 ≤ z) :
    Tendsto (fun n => (g.spike x hz n).result P - g.result P) atTop (𝓝 (offset P g x z)) := by
  simp only [Probe.result, ← integral_sub ((g.spike x hz _).integrable P) (g.integrable P)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1+1)
    (fun n => (((g.spike x hz n).measurable.sub g.measurable).aestronglyMeasurable))
    (integrable_const _) (fun n => ae_of_all _ fun μ => (norm_sub_le ..).trans
      (add_le_add ((g.spike x hz n).norm_bound μ) (g.norm_bound μ))) ?_
  filter_upwards [hP.reg] with μ hμ
  have he : ∀ n, (g.spike x hz n).test μ - g.test μ =
      g.test μ * (exp (-(HeatStart.evolve μ (lag n) x * z)) - 1) := by
    intro n
    change exp (-(∫ y, g.f y + z * heatKernel (lag n) (x-y) ∂(μ:Measure ℝ))) - _ = _
    rw [integral_add (g.f.integrable _) ((HeatStart.slice_integrable μ (lag_mem n).1 x).const_mul _),
      integral_const_mul,neg_add,exp_add,mul_sub,mul_one,mul_comm _ z]
    rfl
  simp only [he]
  exact tendsto_const_nhds.mul ((((Regular.heat_trace (recoveredProfile μ).continuous
    (recover_spec hμ) x).mul_const z).neg.rexp).sub_const _)

theorem insert_bound (hP : Envelope P q C) (hQ : Envelope Q q C)
    (hs : ∀ r, level P Q η r ≤ S) (hz : 0 ≤ z) :
    offset P g x z - offset Q g x z ≤ (S-level P Q η g) +
      η*(z + exp (-g.mass)*(1-exp (-z))) := by
  refine le_of_tendsto ((spike_limit g x hP hz).sub (spike_limit g x hQ hz))
    (.of_forall fun n => ?_)
  have h := hs (g.spike x hz n)
  rw [level,diff,Probe.mass_spike,penalty_add] at h
  rw [level,diff]
  linarith only [h]


theorem offset_integral (P : Law) [IsFiniteMeasure P] (l : CutLaw j q d) :
    Integrable (offset P g x) l.ν ∧
    Integrable (fun μ => g.test μ * ∫ z, exp (-(value μ x*z)) - 1 ∂l.ν) P ∧
    (∫ z, offset P g x z ∂l.ν) =
      ∫ μ, g.test μ * ∫ z, exp (-(value μ x*z)) - 1 ∂l.ν ∂P := by
  let f := fun μ z => g.test μ * (exp (-(value μ x*z))-1)
  have hi : Integrable (Function.uncurry f) (P.prod l.ν) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((g.measurable.comp measurable_fst).mul
        ((((meas_at x).comp measurable_fst).mul measurable_snd).neg.exp.sub_const 1)).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae l.pos] with p hp
    change ‖g.test p.1 * (exp (-(value p.1 x * p.2))-1)‖ ≤ 1
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (g.norm_bound _)).trans ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [(exp_pos (-(value p.1 x * p.2))).le,
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (val_nonneg p.1 x) hp))]
  refine ⟨hi.integral_prod_right,?_,?_⟩
  · simpa only [Function.uncurry,f,integral_const_mul] using hi.integral_prod_left
  · simpa only [offset,f,integral_const_mul] using (integral_integral_swap hi).symm

theorem offset_approx (hP : Envelope P q C) (hj : 1 ≤ j) (hq : j ≤ q) (hd : 0 ≤ d)
    (l : CutLaw j q d) :
    ∀ᵐ y : ℝ ∂volume, spatial P g j y -
      (l.b * spatial P g 1 y + ∫ z, offset P g y z ∂l.ν) ∈ Icc 0 (d*C) := by
  filter_upwards [hP.weighted g (zero_lt_one.trans_le hj) hq, hP.weighted g zero_lt_one (hj.trans hq),
    hP.weighted g (zero_lt_one.trans_le (hj.trans hq)) le_rfl] with y hjy h1y hqy
  obtain ⟨_,hi,he⟩ := offset_integral g y P l
  have hbi : Integrable (fun μ => l.b * (g.test μ * value μ y ^ (1:ℝ)) + g.test μ * ∫ z, exp (-(value μ y*z)) - 1 ∂l.ν) P := (h1y.1.const_mul l.b).add hi
  rw [spatial,spatial,he,← integral_const_mul (μ:=P) l.b,← integral_add (h1y.1.const_mul _) hi,
    ← integral_sub hjy.1 hbi]
  have hpoint := fun μ => l.approx _ (val_nonneg μ y)
  constructor
  · apply integral_nonneg
    intro μ
    simp only [Pi.zero_apply,rpow_one]
    nlinarith only [mul_nonneg (g.positive μ) (hpoint μ).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hqy.2 hd)
  rw [spatial,← integral_const_mul]
  apply integral_mono (hjy.1.sub' hbi) (hqy.1.const_mul _)
  intro μ
  simp only [rpow_one]
  linarith only [mul_le_mul_of_nonneg_left (hpoint μ).2 (g.positive μ)]


theorem integrated_insert (hP : Envelope P q C) (hQ : Envelope Q q C)
    (hη : 0 ≤ η) (hs : ∀ r, level P Q η r ≤ S) (l : CutLaw j q d) :
    (∫ z, offset P g x z ∂l.ν) - (∫ z, offset Q g x z ∂l.ν) ≤
      l.ν.real univ * (S-level P Q η g) + η*(l.b+exp (-g.mass)*(l.b-1/2)) := by
  have he : Integrable (fun z => 1-exp (-z)) l.ν := by
    exact (exp_minus_integrable l.pos zero_le_one).neg.congr (ae_of_all _ fun z => by simp)
  have hi : Integrable (fun z => z + exp (-g.mass)*(1-exp (-z))) l.ν :=
    l.first.add (he.const_mul _)
  have hk : Integrable (fun z => (S-level P Q η g) +
      η*(z + exp (-g.mass)*(1-exp (-z)))) l.ν := (integrable_const _).add (hi.const_mul _)
  rw [← integral_sub (offset_integral g x P l).1 (offset_integral g x Q l).1]
  refine (integral_mono_ae ((offset_integral g x P l).1.sub' (offset_integral g x Q l).1)
    hk (l.pos.mono fun _ hz => insert_bound g x hP hQ hs hz)).trans ?_
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,smul_eq_mul,
    integral_const_mul,integral_add l.first (he.const_mul _),integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add l.dom (mul_le_mul_of_nonneg_left l.gap (exp_pos _).le)) hη)

theorem insert_rate (k : Probe) (hP : Envelope P q C) (hQ : Envelope Q q C)
    (hη : 0 ≤ η) (hs : ∀ r, level P Q η r ≤ S) (hj : 1 ≤ j)
    (hq : j ≤ q) (hd : 0 ≤ d) (l : CutLaw j q d) :
    rate P g k j - rate Q g k j - l.b * (rate P g k 1 - rate Q g k 1) ≤
      (l.ν.real univ * (S-level P Q η g) + η*(l.b+exp (-g.mass)*(l.b-1/2)) + d*C)*k.mass := by
  have hp := hP.integrable_rate g k (zero_lt_one.trans_le hj) hq
  have hp' := hP.integrable_rate g k zero_lt_one (hj.trans hq)
  have hq₀ := hQ.integrable_rate g k (zero_lt_one.trans_le hj) hq
  have hq' := hQ.integrable_rate g k zero_lt_one (hj.trans hq)
  rw [rate,rate,rate,rate,← integral_sub hp hq₀,← integral_sub hp' hq',
    ← integral_const_mul,← integral_sub (hp.sub' hq₀) ((hp'.sub' hq').const_mul _),
    show k.mass = ∫ x, k.f x from rfl,← integral_const_mul]
  apply integral_mono_ae ((hp.sub' hq₀).sub' ((hp'.sub' hq').const_mul _)) (k.int.const_mul _)
  filter_upwards [offset_approx g hP hj hq hd l,offset_approx g hQ hj hq hd l] with y hy hy'
  have ha := integrated_insert g y hP hQ hη hs l
  linarith only [mul_le_mul_of_nonneg_right hy.2 (k.pos y),
    mul_le_mul_of_nonneg_right hy'.1 (k.pos y),mul_le_mul_of_nonneg_right ha (k.pos y)]
end Unified.Resolve
