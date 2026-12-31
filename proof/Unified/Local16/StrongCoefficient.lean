import Unified.Local16.StrongDifference
import Unified.Absorption

/- A short lag gives a small operator constant. For white noise the
exponent of the volume is exactly zero, even on the whole line. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

variable {B h : ℝ≥0} {ω : Ω}

structure Fixed (a : ℝ) where
  ξ : ℝ
  pos : 0 < ξ
  A : Set ℝ
  interval : OrdConnected A
  bounded : a < 2 → Bornology.IsBounded A
  full : a = 2 → A = univ

def Fixed.scheme (b : Fixed a) : Scheme a :=
  .regularized b.ξ b.pos b.A b.interval b.bounded b.full

def Fixed.lip (b : Fixed a) (γ : ℝ) := γ * b.ξ ^ (γ-1)

def radius (h : ℝ≥0) := Real.sqrt (Real.sqrt (h:ℝ) / Real.sqrt Real.pi)

def Fixed.box (b : Fixed a) (B : ℝ≥0) := Ioc (0:ℝ) (B:ℝ) ×ˢ b.A

def Fixed.cost (b : Fixed a) (B : ℝ≥0) : ℝ≥0∞ :=
  volume (b.box B) ^ (1/a-1/2 : ℝ)

def Fixed.coeff (b : Fixed a) (γ : ℝ) (B h : ℝ≥0) :=
  ENNReal.ofReal (b.lip γ * radius h) * b.cost B

def Fixed.diff (b : Fixed a) (γ : ℝ) (T : ℝ≥0) (u v : Paths.Field Ω) :=
  Conv.integrand T 1 (amplitude b.scheme γ u) -
    Conv.integrand T 1 (amplitude b.scheme γ v)

def Same (R : ℝ≥0) (u v : Paths.Field Ω) (ω : Ω) :=
  realField u ω =ᵐ[Clock.spaceTime R] realField v ω

def gap (u v : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  eLpNorm (realField u ω - realField v ω) 2 (Clock.spaceTime T)

variable {b : Fixed a}

omit m in
theorem increment {ξ x y : ℝ} (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(x + ξ)^γ - (y + ξ)^γ| ≤ γ * ξ^(γ-1) * |x-y| := by
  rcases le_total y x with h|h
  · have hle : y + ξ ≤ x + ξ := by gcongr
    rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) hle hg))]
    simpa only [add_sub_add_right_eq_sub] using
      Absorption.power_increment hξ hg hg' (le_add_of_nonneg_left hy) hle
  · have hle : x + ξ ≤ y + ξ := by gcongr
    rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) hle hg))]
    simpa only [add_sub_add_right_eq_sub] using
      Absorption.power_increment hξ hg hg' (le_add_of_nonneg_left hx) hle

omit m in
theorem amplitude_lip (b : Fixed a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (t : ℝ≥0) (ω : Ω) (x : ℝ) :
    |(amplitude b.scheme γ u t ω x : ℝ) - (amplitude b.scheme γ v t ω x : ℝ)| ≤
      b.lip γ * |(u t ω x : ℝ) - (v t ω x : ℝ)| := by
  have hξ := b.pos
  have nonneg (z : ℝ≥0) : 0 ≤ ((z:ℝ)+b.ξ)^γ - b.ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left z.val_nonneg) hg)
  by_cases hx : x ∈ b.A
  · simp only [Fixed.scheme,amplitude,hx,ite_true,Real.coe_toNNReal _ (nonneg _),
      sub_sub_sub_cancel_right]
    exact increment hξ hg hg' (u t ω x).val_nonneg (v t ω x).val_nonneg
  · simp only [Fixed.scheme,amplitude,hx,ite_false,sub_self,abs_zero,Fixed.lip]
    positivity

omit m in
theorem atom_lag {s : ℝ≥0} (hs : (T:ℝ) - (s:ℝ) ≤ (h:ℝ)) (y : ℝ) :
    ‖Conv.atom T s y‖ ≤ radius h := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Conv.atom_norm_sq,Real.sq_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)

omit m in
theorem cost_fin (b : Fixed a) (ha : 0 < a) (ha' : a ≤ 2) (B : ℝ≥0) :
    b.cost B ≠ ∞ := by
  unfold Fixed.cost
  rcases ha'.eq_or_lt with eq|lt
  · simp [eq]
  have hn : 0 ≤ (1/a-1/2 : ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le ha lt.le)
  apply ENNReal.rpow_ne_top_of_nonneg hn
  rw [Fixed.box,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (b.bounded lt).measure_lt_top.ne

omit m in
theorem coeff_fin (b : Fixed a) (ha : 0 < a) (ha' : a ≤ 2) (γ : ℝ) (B h : ℝ≥0) :
    b.coeff γ B h ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cost_fin b ha ha' B)

omit m in
theorem short_lag (b : Fixed a) (ha : 0 < a) (ha' : a ≤ 2) (γ : ℝ) (B : ℝ≥0) :
    ∃ h : ℝ≥0, 0 < h ∧ factor a * b.coeff γ B h < 1 := by
  have hm := cost_fin b ha ha' B
  let f := fun h : ℝ≥0 => (factor a).toReal * ((b.lip γ * radius h) * (b.cost B).toReal)
  have hc : Continuous f := by unfold f radius; fun_prop
  have hz : f 0 < 1 := by simp [f,radius]
  obtain ⟨h,hp,hh⟩ := (eventually_mem_nhdsWithin.and
    (((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).eventually
      (gt_mem_nhds hz))).exists
  refine ⟨h,hp,?_⟩
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (factor_fin _)
    (coeff_fin b ha ha' γ B h)) ENNReal.one_ne_top).mp
  rw [Fixed.coeff,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_one]
  by_cases hp' : 0 ≤ b.lip γ * radius h
  · rw [ENNReal.toReal_ofReal hp']
    exact hh
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hp')]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem diff_pred (b : Fixed a) (γ : ℝ) (T : ℝ≥0)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) : Tail.Pred F (b.diff γ T u v) :=
  Measurable.sub (Conv.integrand_pred (amplitude_pred b.scheme γ hu) T 1)
    (Conv.integrand_pred (amplitude_pred b.scheme γ hv) T 1)

omit m in
theorem diff_bound (b : Fixed a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hl : T ≤ R+h) (he : Same R u v ω) :
    ∀ᵐ z ∂Clock.spaceTime T, ‖b.diff γ T u v z.1.toNNReal ω z.2‖ ≤
      (b.lip γ * radius h) * ‖(realField u ω - realField v ω) z‖ := by
  rw [Same,Conv.spaceTime_eq] at he
  rw [Conv.spaceTime_eq]
  have hx := ae_restrict_iff' (measurableSet_Ioc.preimage (measurable_fst (β:=ℝ))) |>.mp he
  filter_upwards [ae_restrict_of_ae hx,ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)]
    with z hz hzt
  have hs : z.1 ∈ Ioc (0:ℝ) (T:ℝ) := hzt
  simp only [Fixed.diff,Pi.sub_apply,Conv.integrand,Real.rpow_one,← sub_smul,norm_smul,
    realField,Real.norm_eq_abs]
  by_cases hzr : z.1 ≤ (R:ℝ)
  · have h' : u z.1.toNNReal ω z.2 = v z.1.toNNReal ω z.2 :=
      NNReal.coe_injective (hz ⟨hs.1,hzr⟩)
    simp [Fixed.scheme,amplitude,h']
  have hs' : (T:ℝ) - (z.1.toNNReal:ℝ) ≤ h := by
    rw [Real.coe_toNNReal _ hs.1.le]
    have ha : (T:ℝ) ≤ (R:ℝ) + h := hl
    linarith [hs.2]
  have hξ := b.pos
  have hpos : 0 ≤ b.lip γ := by unfold Fixed.lip; positivity
  refine (mul_le_mul (amplitude_lip b hg hg' _ _ _) (atom_lag hs' _) (norm_nonneg _)
    (mul_nonneg hpos (abs_nonneg _))).trans_eq ?_
  ring

end Unified.Local16.Strong
