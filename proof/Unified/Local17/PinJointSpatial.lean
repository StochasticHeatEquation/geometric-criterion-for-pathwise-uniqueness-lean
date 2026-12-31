/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/Spatial.lean. -/
import Unified.Local17.PinJointDensity
import Unified.TimeWeight

open MeasureTheory Filter Set Unified Translation G17Closed.Conditional SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace G17Closed.Joint

def boxMeasure (t : ℝ) := (volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ)
instance (t : ℝ) : SFinite (boxMeasure t) := by unfold boxMeasure; infer_instance

def kernelPower (a t x z : ℝ) (p : ℝ × ℝ) :=
  ENNReal.ofReal (|difference (t-p.1) x z p.2| ^ a)

theorem measurable_kernelPower (a t x z : ℝ) : Measurable (kernelPower a t x z) := by
  have h (w : ℝ) : Measurable (fun p : ℝ × ℝ => heatKernel (t-p.1) (w-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_fst))
      ?_ measurable_const
    fun_prop
  exact ((continuous_abs.measurable.comp ((h x).sub (h z))).pow_const a).ennreal_ofReal

theorem weighted_kernel {a b t x z D : ℝ} (ha : 1 ≤ a)
    (h : IntegrableOn (fun s => weight b s * spatial a (t-s) x z) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, weight b s * spatial a (t-s) x z) ≤ D) :
    (∫⁻ p, kernelPower a t x z p * ENNReal.ofReal (weight b p.1) ∂boxMeasure t) ≤
      ENNReal.ofReal D := by
  have hm : Measurable (weight b) := by unfold weight; fun_prop
  unfold boxMeasure
  rw [lintegral_prod (fun p => kernelPower a t x z p * ENNReal.ofReal (weight b p.1)) (((measurable_kernelPower a t x z).mul (hm.comp measurable_fst).ennreal_ofReal).aemeasurable),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply le_trans _ (ENNReal.ofReal_le_ofReal h.2)
  rw [ofReal_integral_eq_lintegral_ofReal h.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _)) (nonneg_spatial _ _ _ _))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hn : 0 ≤ weight b s := add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hn, mul_comm]
  unfold spatial difference
  rw [ofReal_integral_eq_lintegral_ofReal (Spatial.estimate ha (sub_pos.mpr hs.2) x z).1
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  exact le_rfl

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

def incrementClock (u : Paths.Field Ω) (a γ t x z : ℝ) (ω : Ω) :=
  ∫⁻ p, kernelPower a t x z p * (u p.1.toNNReal ω p.2 : ℝ≥0∞)^(a*γ) ∂boxMeasure t

theorem clock_mean (path : Paths.PathData P F α μ X u) (γ t x z : ℝ) :
    (∫⁻ ω, incrementClock u α γ t x z ω ∂P) =
    ∫⁻ p, kernelPower α t x z p *
      (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞)^(α*γ) ∂P) ∂boxMeasure t := by
  have hu : Measurable (fun p : Ω × ℝ × ℝ => u p.2.1.toNNReal p.1 p.2.2) :=
    (predictable_measurable F path.predictable).comp
      (show Measurable (fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)
  unfold incrementClock
  rw [lintegral_lintegral_swap (by
    exact (((measurable_kernelPower α t x z).comp measurable_snd).mul
      (hu.coe_nnreal_ennreal.pow_const _)).aemeasurable)]
  apply lintegral_congr
  intro p
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem stable_clock (path : Paths.PathData P F α μ X u)
    {t C H : ℝ} (ht : 0 < t) (ha : 1 < α) (ha' : α < 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (hH : 0 < H) (hH' : H < min 1 ((3-α)/α))
    {J : Mild.Test → Ω → ℝ}
    (op : ∀ s ∈ Ioc 0 t, Mild.Operator P X s.toNNReal J)
    (bound : ∀ s ∈ Ioc 0 t, SmoothedBound P μ J s.toNNReal (scaling α γ) γ (α*γ) C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x z,
      (∫⁻ ω, incrementClock u α γ t x z ω ∂P) ≤ ENNReal.ofReal (D * |x-z|^(H*α)) := by
  obtain ⟨K,hK,h⟩ := predictable_of_smoothed path ht ha ha'.le hg hg' hc
    (Or.inl ⟨ha',rfl⟩) op bound
  let b := α*γ/2
  have hb : b < 1 := by
    unfold b
    have := mul_lt_mul_of_pos_left hg' (zero_lt_one.trans ha)
    linarith
  let D := timeConstant t α b H (Spatial.C α)
  refine ⟨K * |D|, by positivity,fun x z => ?_⟩
  rw [clock_mean path, mul_assoc, ENNReal.ofReal_mul hK]
  apply le_trans _ (mul_le_mul_right
    (weighted_kernel ha.le (x:=x) (z:=z) (b:=b) (t:=t) (D:=|D| * |x-z|^(H*α))
      ⟨(weighted_strict ht hb ha hH hH' x z).1,
        (weighted_strict ht hb ha hH hH' x z).2.trans
          (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))⟩) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with p hp
  have hp' := hp.1 ha'
  rw [ENNReal.ofReal_mul hK,neg_div] at hp'
  rw [mul_left_comm]
  exact mul_le_mul_right hp' _

omit [IsProbabilityMeasure P] in
theorem clock_to_increment {a H D B q : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (S : ℝ → Ω → ℝ) (A : ℝ → ℝ → ℝ≥0∞)
    (hA : ∀ x z, A x z ≤ ENNReal.ofReal (D * |x-z|^(H*a)))
    (hn : ∀ x z, eLpNorm (fun ω => S x ω - S z ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal B * (A x z)^(1/a : ℝ)) :
    ∀ x z, eLpNorm (fun ω => S x ω - S z ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (B * D^(1/a : ℝ) * |x-z|^H) := by
  intro x z
  have hp : 0 < 1/a := by positivity
  apply (hn x z).trans
  apply (mul_le_mul_right (ENNReal.rpow_le_rpow (hA x z) hp.le) _).trans
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    Real.mul_rpow hd (by positivity),← Real.rpow_mul (abs_nonneg _),
    show H*a*(1/a) = H by field_simp,← ENNReal.ofReal_mul hb,mul_assoc]

theorem stable_increments (path : Paths.PathData P F α μ X u)
    {t C H B q : ℝ} (ht : 0 < t) (ha : 1 < α) (ha' : α < 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (hH : 0 < H) (hH' : H < min 1 ((3-α)/α))
    {J : Mild.Test → Ω → ℝ}
    (op : ∀ s ∈ Ioc 0 t, Mild.Operator P X s.toNNReal J)
    (bound : ∀ s ∈ Ioc 0 t, SmoothedBound P μ J s.toNNReal (scaling α γ) γ (α*γ) C)
    (S : ℝ → Ω → ℝ) (hb : 0 ≤ B) (_hq : 1 ≤ q) (_hqa : q < α)
    (hn : ∀ x z, eLpNorm (fun ω => S x ω - S z ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal B * (∫⁻ ω, incrementClock u α γ t x z ω ∂P)^(1/α : ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z, eLpNorm (fun ω => S x ω - S z ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (L * |x-z|^H) := by
  obtain ⟨D,hd,hA⟩ := stable_clock path ht ha ha' hg hg' hc hH hH' op bound
  exact ⟨B * D^(1/α : ℝ), by positivity,
    clock_to_increment (zero_lt_one.trans ha) hH hd hb S _ hA hn⟩
end G17Closed.Joint
