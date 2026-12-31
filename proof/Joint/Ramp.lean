import Unified.MildSemigroup
import SHEClosed.Conditional.AveragedIdentity

open MeasureTheory Filter Set Unified Gaussian Mild SHEClosed.Conditional
open scoped NNReal Topology
noncomputable section
namespace SHEClosed.Joint

theorem triangle_integral {T : ℝ} {d : ℝ → ℝ} (hd : IntegrableOn d (Ioc 0 T)) :
    IntegrableOn (fun s => ∫ r in Ioc 0 s, d r) (Ioc 0 T) ∧
    IntegrableOn (fun s => (T-s)*d s) (Ioc 0 T) ∧
    (∫ s in Ioc 0 T, ∫ r in Ioc 0 s, d r) = ∫ s in Ioc 0 T, (T-s)*d s := by
  let ν := volume.restrict (Ioc 0 T)
  let g := fun r s : ℝ => if r < s then d r else 0
  have h : Integrable (Function.uncurry g) (ν.prod ν) := by
    exact (Integrable.comp_fst hd ν).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hl : (fun s => ∫ r, g r s ∂ν) =ᵐ[ν] (fun s => ∫ r in Ioc 0 s, d r) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with s hs
    change (∫ r, (Iio s).indicator d r ∂ν) = _
    rw [integral_indicator measurableSet_Iio, show ν = _ from rfl,
      Measure.restrict_restrict measurableSet_Iio, inter_comm]
    apply setIntegral_congr_set
    filter_upwards [Iio_ae_eq_Iic (μ := volume) (a:=s)] with x hx
    rw [mem_inter_iff, show (x ∈ Iio s) ↔ (x ∈ Iic s) from hx, ← mem_inter_iff, Ioc_inter_Iic, min_eq_right hs.2]
  have hr : (fun r => ∫ s, g r s ∂ν) =ᵐ[ν] (fun r => (T-r)*d r) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with r hr
    change (∫ s, (Ioi r).indicator (fun _ => d r) s ∂ν) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_comm,Ioc_inter_Ioi,max_eq_right hr.1.le,setIntegral_const,Real.volume_real_Ioc_of_le hr.2,
      smul_eq_mul]
  exact ⟨h.integral_prod_right.congr hl,h.integral_prod_left.congr hr,
    (integral_congr_ae hl).symm.trans ((integral_integral_swap (f:=g) h).symm.trans
      (integral_congr_ae hr))⟩

def ramp (T : ℝ≥0) (f : ℝ → ℝ) : Family := fun t x => (T-t)*f x

theorem ramp_lap (T : ℝ≥0) (f : ℝ → ℝ) :
    spaceDeriv (ramp T f) = fun t x => (T-t)*deriv (deriv f) x := by
  ext t x
  unfold spaceDeriv
  rw [show deriv (ramp T f t) = fun y => (T-t)*deriv f y from funext fun _ =>
    deriv_const_mul_field (v:=f) _]
  exact deriv_const_mul_field _

theorem ramp_regular (T : ℝ≥0) {f : ℝ → ℝ} (hf : IsTest f) :
    ∃ C, Regular T (ramp T f) (fun _ x => -f x) C := by
  have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  obtain ⟨D,hD⟩ := hf.2.deriv.deriv.exists_bound_of_continuous hd
  have hb := (norm_nonneg _).trans (hB 0)
  have hD' := (norm_nonneg _).trans (hD 0)
  refine ⟨T*B+B+T*D,by positivity,fun s _ => ⟨contDiff_const.mul hf.1,hf.2.mul_left⟩,?_,?_,?_,?_⟩
  · intro s _ x
    simpa [ramp] using ((hasDerivAt_id' s).const_sub (T:ℝ)).mul_const (f x)
  · rw [ramp_lap]
    exact ((continuous_const.sub continuous_fst).mul (hd.comp continuous_snd)).continuousOn
  · exact (hf.1.continuous.comp continuous_snd).neg.continuousOn
  · intro s hs x
    rw [ramp_lap]
    simp only [ramp,norm_mul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have hh : 0 ≤ (T:ℝ)-s := sub_nonneg.mpr hs.2
    have h₁ := mul_le_mul (sub_le_self (T:ℝ) hs.1) (hB x) (norm_nonneg _) T.val_nonneg
    have h₂ := mul_le_mul (sub_le_self (T:ℝ) hs.1) (hD x) (norm_nonneg _) T.val_nonneg
    simp only [Real.norm_eq_abs] at h₁ h₂ hB
    have htb := mul_nonneg T.val_nonneg hb
    have htd := mul_nonneg T.val_nonneg hD'
    exact ⟨h₁.trans ((le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right htd)),
      (hB x).trans ((le_add_of_nonneg_left htb).trans (le_add_of_nonneg_right htd)),
      h₂.trans (le_add_of_nonneg_left (add_nonneg htb hb))⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Paths.Process Ω}
    {J : Test → Ω → ℝ} {T : ℝ≥0} {f : ℝ → ℝ}

def weakNoise (X : Paths.Process Ω) (f : ℝ → ℝ) (ω : Ω) (s : ℝ) :=
  Gaussian.pair (X s.toNNReal ω) f - Gaussian.pair (X 0 ω) f -
    1/2 * (∫ r in Ioc 0 s, drift X f ω r)

theorem ramp_integral (op : Operator P X T J) (hf : IsTest f)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IntegrableOn (weakNoise X f ω) (Ioc 0 (T:ℝ)) ∧
      (∫ s in Ioc 0 (T:ℝ), weakNoise X f ω s) = J (onTime T (ramp T f)) ω := by
  obtain ⟨C,hreg⟩ := ramp_regular T hf
  filter_upwards [op.dynamic hreg hc, op.weak (s:=0) bot_le le_rfl hf] with ω h h'
  have hd : IntegrableOn (drift X f ω) (Ioc 0 (T:ℝ)) := by simpa using h'.1
  obtain ⟨hi,hj,he⟩ := triangle_integral hd
  let R := rate (fun t => X t ω) (ramp T f) (fun _ x => -f x)
  let a := Gaussian.pair (X 0 ω) f
  let D := drift X f ω
  let B := Ioc 0 (T:ℝ)
  have hr : IntegrableOn R B := h.1
  have ha : IntegrableOn (fun _ => a) B := integrableOn_const measure_Ioc_lt_top.ne
  have eq : weakNoise X f ω = fun s =>
      1/2 * (((T:ℝ)-s)*D s) - R s - a - 1/2 * (∫ r in Ioc 0 s, D r) := by
    ext s
    simp only [weakNoise,R,rate,ramp_lap,a,D,drift,Gaussian.pair,integral_const_mul,integral_neg]
    ring
  have h0 := h.2
  change Gaussian.pair (X T ω) (fun x => ((T:ℝ)-T)*f x) =
    Gaussian.pair (X 0 ω) (fun x => ((T:ℝ)-0)*f x) + (∫ s in B, R s) + _ at h0
  simp only [Gaussian.pair, sub_self,zero_mul,integral_zero,sub_zero,integral_const_mul] at h0
  change 0 = (T:ℝ)*a + (∫ s in B, R s) + _ at h0
  rw [eq]
  have hk := ((hj.const_mul (1/2:ℝ)).sub hr).sub ha
  refine ⟨hk.sub (hi.const_mul _),?_⟩
  erw [integral_sub hk (hi.const_mul (1/2:ℝ)), integral_sub ((hj.const_mul (1/2:ℝ)).sub hr) ha,
    integral_sub (hj.const_mul (1/2:ℝ)) hr, integral_const_mul, integral_const_mul,
    setIntegral_const,Real.volume_real_Ioc_of_le T.val_nonneg,sub_zero,smul_eq_mul]
  change 1/2 * (∫ s in B, ((T:ℝ)-s)*D s) - (∫ s in B, R s) - (T:ℝ)*a -
    1/2 * (∫ s in B, ∫ r in Ioc 0 s, D r) = _
  change (∫ s in B, ∫ r in Ioc 0 s, D r) = _ at he
  rw [he]
  dsimp [D,B] at *
  linarith

def ramps (J : Test → Ω → ℝ) (f : ℝ → ℝ) (q : ℚ) :=
  J (onTime (Real.toNNReal q) (ramp (Real.toNNReal q) f))

theorem time_ibp_of_operator (op : ∀ T, Operator P X T J) (hf : IsTest f)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    TimeIBP P (weakNoise X f) (ramps J f) := by
  constructor
  · apply ae_all_iff.mpr
    intro n
    filter_upwards [ramp_integral (op n) hf hc] with ω h
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
    simpa using h.1
  · intro q hq
    filter_upwards [ramp_integral (op (Real.toNNReal q)) hf hc] with ω h
    rw [intervalIntegral.integral_of_le hq.le]
    simpa only [ramps, Real.coe_toNNReal _ hq.le] using h.2

end SHEClosed.Joint
