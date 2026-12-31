import Unified.DotTakeover.GroupBoxMoment
open MeasureTheory Set SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxClock
open SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {a γ k C L H t R x z η : ℝ} {T : ℝ≥0} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

def diffCost (L t k γ C a H R : ℝ) :=
  cost L t k γ C (a*γ) * |timeConstant t a (a*γ/2) H (kernelCost R a)|

theorem diffCost_nonneg (L k γ a H R : ℝ) (ht : 0 < t) (hc : 0 ≤ C) :
    0 ≤ diffCost L t k γ C a H R :=
  mul_nonneg (cost_nonneg _ _ _ _ ht hc) (abs_nonneg _)

theorem mean_clock (path : Paths.WeakData P F a μ X u) (hL : mass μ ≤ L)
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (smoothing : ∀ T, ∃ J, Operator P X T J ∧ SmoothedBound P μ J T k γ (a*γ) C)
    (hk : 0 < k) (hc : 0 ≤ C) (hH : 0 < H) (hH' : H < min 1 ((3-a)/a))
    (hx : |x| ≤ R) (hz : |z| ≤ R) :
    (∫⁻ w, incrementClock u a γ t x z w ∂P) ≤
      ENNReal.ofReal (diffCost L t k γ C a H R * |x-z|^(H*a)) := by
  have ha0 := zero_lt_one.trans ha
  have hg0 := (div_nonneg zero_le_one ha0.le).trans hg
  have hj := (div_le_iff₀' ha0).mp hg
  have hj' : a*γ < a := by simpa using mul_lt_mul_of_pos_left hg' ha0
  rw [clock_mean path]
  refine le_trans ?_ (time_wide (cost_nonneg L k γ (a*γ) ht hc) ht ht₁ ha
    (show a*γ/2 < 1 by linarith) hH hH' hx hz)
  apply lintegral_mono_ae
  filter_upwards [density_power path hL ht ht₁ smoothing hk hg0 hg'.le hc hj
    (hj'.le.trans ha')] with p hp
  exact mul_le_mul_right hp _

theorem first_moment (path : Paths.WeakData P F a μ X u) (ht : 0 < T)
    (ha : 1 < a) (hg : 1/a ≤ γ) {B : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hA : (∫⁻ w, incrementClock u a γ T x z w ∂P) ≤ ENNReal.ofReal (C * |x-z|^(H*a)))
    (hn : (∀ᵐ ω ∂P, incrementClock u a γ T x z ω ≠ ∞) →
      eLpNorm (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) (ENNReal.ofReal (1:ℝ)) P ≤
        ENNReal.ofReal B * (∫⁻ w,incrementClock u a γ T x z w ^ ((1:ℝ)/a) ∂P) ^ (1/(1:ℝ):ℝ)) :
    eLpNorm (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) 1 P ≤
      ENNReal.ofReal (B * C^(1/a:ℝ) * |x-z|^H) := by
  have ha0 := zero_lt_one.trans ha
  have hg0 : 0 < γ := lt_of_lt_of_le (by positivity) hg
  have hm : Measurable (incrementClock u a γ T x z) := by
    rw [← delta_clock path ha0 hg0]
    exact (delta_pred path.predictable γ T x z).clock _ _ _
  have hf := ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA)
  have he := prob_power (P:=P) (by positivity : 0 < 1/a) ((div_le_one ha0).mpr ha.le) hm
  have hn' := hn (hf.mono fun _ hw => hw.ne)
  rw [ENNReal.ofReal_one,div_one,ENNReal.rpow_one] at hn'
  refine hn'.trans ((mul_le_mul_right (he.trans (ENNReal.rpow_le_rpow hA (by positivity))) _).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.mul_rpow hc (by positivity),
    ← Real.rpow_mul (abs_nonneg _), show H*a*(1/a) = H by field_simp, ← ENNReal.ofReal_mul hb,mul_assoc]

end SHEClosed.Actual.BoxClock
#print axioms SHEClosed.Actual.BoxClock.mean_clock
#print axioms SHEClosed.Actual.BoxClock.first_moment
