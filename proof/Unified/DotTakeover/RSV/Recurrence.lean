import Unified.DotTakeover.RSV.Kernel

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

/-- Carries absolute integrability through each use of linearity. -/
structure Moment (p : ℝ) (u : ℝ → ℝ) (c : ℝ) : Prop where
  int : IntegrableOn u (Ioo 0 1)
  eqn : (Real.Gamma (1-p))⁻¹ * (∫ y in Ioo 0 1, u y) = c

variable {p i z a b : ℝ} {u v B : ℝ → ℝ}

theorem Moment.add (hu : Moment p u a) (hv : Moment p v b) :
    Moment p (fun y => u y + v y) (a+b) := by
  refine ⟨hu.int.integrable.add hv.int.integrable, ?_⟩
  rw [integral_add hu.int.integrable hv.int.integrable, mul_add, hu.eqn, hv.eqn]

theorem Moment.sub (hu : Moment p u a) (hv : Moment p v b) :
    Moment p (fun y => u y - v y) (a-b) := by
  refine ⟨hu.int.integrable.sub hv.int.integrable, ?_⟩
  rw [integral_sub hu.int.integrable hv.int.integrable, mul_sub, hu.eqn, hv.eqn]

theorem Moment.scale (hu : Moment p u a) (c : ℝ) :
    Moment p (fun y => c * u y) (c*a) := by
  refine ⟨hu.int.integrable.const_mul c, ?_⟩
  rw [integral_const_mul, mul_left_comm, hu.eqn]

theorem Moment.congr (hu : Moment p u a) (h : EqOn u v (Ioo 0 1)) :
    Moment p v a := by
  refine ⟨(integrableOn_congr_fun h measurableSet_Ioo).mp hu.int, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo h, hu.eqn]

theorem moment_T (hp : 0 < p) (hp1 : p < 1) (hi : 0 ≤ i)
    (hz : 0 < z) (hb : BoundedOnPos B) :
    Moment p (integrand p i B z) (T p i B z) :=
  ⟨integrand_int hp hp1 hi hz hb, rfl⟩

theorem kernel_succ {y : ℝ} (hy : 0 < y) (p i : ℝ) :
    betaKernel (p+(i+1)) (1-p) y = y * betaKernel (p+i) (1-p) y := by
  unfold betaKernel
  rw [show p+(i+1)-1 = (p+i-1)+1 by ring, Real.rpow_add hy, Real.rpow_one]
  ring

def flux (p i : ℝ) (B : ℝ → ℝ) (z y : ℝ) :=
  y^(p+i) * (1-y)^(1-p) * B (z/y)

def fluxD (p i : ℝ) (B : ℝ → ℝ) (z y : ℝ) :=
  ((p+i)*integrand p i B z y - integrand p i (delta B) z y) -
  ((i+1)*integrand p (i+1) B z y - integrand p (i+1) (delta B) z y)

theorem flux_deriv (p i : ℝ) (hz : 0 < z) (hb : EulerC1 B)
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (flux p i B z) (fluxD p i B z y) y := by
  have hy0 := hy.1
  have hy1 := sub_pos.mpr hy.2
  have d := hasDerivAt_id' y
  have d1 : HasDerivAt (fun t : ℝ => t^(p+i)) ((p+i)*y^(p+i-1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
  have d2 : HasDerivAt (fun t : ℝ => (1-t)^(1-p))
      ((-1)*(1-p)*(1-y)^(1-p-1)) y :=
    (d.const_sub 1).rpow_const (Or.inl hy1.ne')
  have d3 := (hb.diff _ (div_pos hz hy0)).hasDerivAt.comp y
    ((hasDerivAt_const y z).fun_div d hy0.ne')
  have hpw : y^(p+i) = y^(p+i-1)*y := by
    conv_lhs => rw [show p+i = p+i-1+1 by ring, Real.rpow_add hy0, Real.rpow_one]
  have hqw : (1-y)^(1-p) = (1-y)^(1-p-1)*(1-y) := by
    conv_lhs => rw [show 1-p = 1-p-1+1 by ring, Real.rpow_add hy1, Real.rpow_one]
  convert (d1.mul d2).mul d3 using 1
  all_goals first
    | rfl
    | (simp only [fluxD, integrand, kernel_succ hy0 p i]
       simp only [betaKernel, delta, Function.comp_apply, Pi.mul_apply, hpw, hqw]
       field_simp [hy0.ne']
       ring)

theorem flux_limit {l : Filter ℝ} {c : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hi : 0 ≤ i)
    (hz : 0 < z) (hb : BoundedOnPos B)
    (hc : c = 0 ∨ c = 1) (ht : Tendsto (fun y : ℝ => y) l (𝓝 c))
    (hl : ∀ᶠ y in l, y ∈ Ioo (0:ℝ) 1) :
    Tendsto (flux p i B z) l (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := hb.bound
  have hq := add_pos_of_pos_of_nonneg hp hi
  have hr := sub_pos.mpr hp1
  let w := fun y : ℝ => y^(p+i) * (1-y)^(1-p)
  have hw : Continuous w :=
    (continuous_id.rpow_const (fun _ => Or.inr hq.le)).mul
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hr.le))
  have he : w c = 0 := by
    rcases hc with rfl | rfl <;> simp [w, Real.zero_rpow hq.ne', Real.zero_rpow hr.ne']
  have hw0 : Tendsto w l (𝓝 0) := by
    simpa only [he, Function.comp_def] using (hw.continuousAt (x := c)).tendsto.comp ht
  have hu : Tendsto (fun y => w y * M) l (𝓝 0) := by simpa using hw0.mul_const M
  have hd : Tendsto (fun y => -(w y * M)) l (𝓝 0) := by simpa using hu.neg
  have hm : ∀ᶠ y in l, |flux p i B z y| ≤ w y * M := by
    filter_upwards [hl] with y hy
    have hw' : 0 ≤ w y := mul_nonneg (Real.rpow_nonneg hy.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _)
    change |w y * B (z/y)| ≤ w y * M
    rw [abs_mul, abs_of_nonneg hw', ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _ (div_pos hz hy.1)) hw'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hu
    (hm.mono fun _ h => (abs_le.mp h).1) (hm.mono fun _ h => (abs_le.mp h).2)

/-- i = 0 and i = 1 are the two reductions required by the paper. -/
theorem T_step (hp : 0 < p) (hp1 : p < 1) (hi : 0 ≤ i)
    (hz : 0 < z) (hb : EulerC1 B) :
    (i+1)*T p (i+1) B z - T p (i+1) (delta B) z =
      (p+i)*T p i B z - T p i (delta B) z := by
  have hi' : 0 ≤ i+1 := by positivity
  have hm : Moment p (fluxD p i B z)
      (((p+i)*T p i B z - T p i (delta B) z) -
        ((i+1)*T p (i+1) B z - T p (i+1) (delta B) z)) :=
    (((moment_T hp hp1 hi hz hb.base).scale (p+i)).sub (moment_T hp hp1 hi hz hb.first)).sub
      (((moment_T hp hp1 hi' hz hb.base).scale (i+1)).sub (moment_T hp hp1 hi' hz hb.first))
  have l0 : Tendsto (flux p i B z) (𝓝[>] 0) (𝓝 0) := by
    refine flux_limit hp hp1 hi hz hb.base (c := 0) (Or.inl rfl) (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with y hy hy'
    exact ⟨hy, hy'⟩
  have l1 : Tendsto (flux p i B z) (𝓝[<] 1) (𝓝 0) := by
    refine flux_limit hp hp1 hi hz hb.base (c := 1) (Or.inr rfl) (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with y hy hy'
    exact ⟨hy', hy⟩
  have hiD : IntervalIntegrable (fluxD p i B z) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hm.int
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ hy => flux_deriv p i hz hb hy) hiD l0 l1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_zero] at h
  have e := hm.eqn
  rw [h, mul_zero] at e
  exact (sub_eq_zero.mp e.symm).symm

theorem euler_recurrence (hp : 0 < p) (hp1 : p < 1) (hi : 0 ≤ i)
    (hz : 0 < z) (hb : EulerC1 B) :
    (i+1)*T p (i+1) B z - delta (T p (i+1) B) z =
      (p+i)*T p i B z - delta (T p i B) z := by
  rw [delta_T hp hp1 (by positivity : 0 ≤ i+1) hz hb, delta_T hp hp1 hi hz hb]
  exact T_step hp hp1 hi hz hb

end Unified.DotTakeover.RSV
