/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Scale.lean. -/
import Unified.Local17.PinWeightedClock
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

def dilate (r : ℝ) := Prod.map (fun s : ℝ => r*s) (fun y : ℝ => Real.sqrt r*y)
def scaled (r k : ℝ) (u : Slice) : Slice :=
  fun p => u (dilate r p) / (r^k).toNNReal

def start (μ : FiniteMeasure ℝ) (r k : ℝ) : FiniteMeasure ℝ :=
  ((r^k * Real.sqrt r)⁻¹).toNNReal • μ.map (fun z => z / Real.sqrt r)

theorem measurable_dilate (r : ℝ) : Measurable (dilate r) :=
  (measurable_const.mul measurable_id).prodMap (measurable_const.mul measurable_id)

theorem scale_volume {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt r)) • (unitBox.map (dilate r)) =
      boxMeasure r := by
  have hs := Real.sqrt_pos.mpr hr
  have ht : ENNReal.ofReal r • Measure.map (r * ·) (volume.restrict (Ioo (0:ℝ) 1)) =
      volume.restrict (Ioc 0 r) := by
    have h := congrArg (fun ν : Measure ℝ => ν.restrict (Ioo 0 r)) (Real.smul_map_volume_mul_left hr.ne')
    simp only [Measure.restrict_smul,Measure.restrict_map (measurable_const_mul r) measurableSet_Ioo,
      preimage_const_mul_Ioo₀ _ _ hr,zero_div,div_self hr.ne',abs_of_pos hr] at h
    exact h.trans (Measure.restrict_congr_set Ioo_ae_eq_Ioc)
  have hy := Real.smul_map_volume_mul_left hs.ne'
  rw [abs_of_pos hs] at hy
  unfold boxMeasure unitBox dilate
  rw [← ht]
  conv_rhs => arg 2; rw [← hy]
  rw [Measure.prod_smul_right,Measure.prod_smul_left,Measure.map_prod_map _ _
      (measurable_const_mul _) (measurable_const_mul _),smul_smul,mul_comm]

theorem scale_heat {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : ℝ) :
    heatKernel (r*s) (Real.sqrt r*x) = heatKernel s x / Real.sqrt r := by
  rw [heatKernel,ite_eq_left (mul_pos hr hs),heatKernel,ite_eq_left hs,
    show 2*Real.pi*(r*s) = r*(2*Real.pi*s) by ring,Real.sqrt_mul hr.le,mul_pow,
    Real.sq_sqrt hr.le, show -(r*x^2)/(2*(r*s)) = -x^2/(2*s) by field_simp]
  rw [mul_inv]
  ring

theorem scale_mean (μ : FiniteMeasure ℝ) {r : ℝ} (hr : 0 < r) (k x : ℝ) :
    HeatStart.evolve (start μ r k) 1 (x/Real.sqrt r) = HeatStart.evolve μ r x / r^k := by
  have hs := Real.sqrt_pos.mpr hr
  unfold HeatStart.evolve start
  rw [FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_map,integral_smul_nnreal_measure,
    NNReal.smul_def,Real.coe_toNNReal _ (by positivity),smul_eq_mul,
    integral_map_of_stronglyMeasurable (f:=fun y => heatKernel 1 (x/Real.sqrt r-y)) (φ:=fun z => z/Real.sqrt r) (by fun_prop)
      (((continuous_heatKernel zero_lt_one).comp (continuous_const.sub continuous_id)).stronglyMeasurable)]
  have h (z : ℝ) : heatKernel 1 (x/Real.sqrt r - z/Real.sqrt r) = Real.sqrt r * heatKernel r (x-z) := by
    have h' := scale_heat hr zero_lt_one ((x-z)/Real.sqrt r)
    rw [mul_one,mul_div_cancel₀ _ hs.ne',eq_div_iff hs.ne'] at h'
    rw [← sub_div,mul_comm,← h']
  simp_rw [h]
  rw [integral_const_mul]
  field_simp

theorem balance {a γ : ℝ} (ha : 1 < a) (hg : γ < 1) :
    1+1/2 + scaling a γ*(a*γ) = (1/2)*a + scaling a γ*a := by
  have hp : 0 < a - a*γ := sub_pos.mpr (by simpa using mul_lt_mul_of_pos_left hg (zero_lt_one.trans ha))
  unfold scaling
  field_simp
  ring

def raw (a j r x : ℝ) (u : Slice) (p : ℝ × ℝ) :=
  ENNReal.ofReal (heatKernel (r-p.1) (x-p.2)) ^ a * (u p : ℝ≥0∞)^j

theorem scale_cost {a γ r : ℝ} (ha : 1 < a) (hg : 0 < γ) (hg' : γ < 1)
    (hr : 0 < r) (x : ℝ) (u : Slice) (p : ℝ × ℝ) (hp : p.1 < 1) :
    (ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt r)) *
      raw a (a*γ) r x u (dilate r p) =
    (ENNReal.ofReal (r ^ scaling a γ))^a *
      cost a (a*γ) (x/Real.sqrt r) (scaled r (scaling a γ) u) p := by
  let k := scaling a γ
  have hs := Real.sqrt_pos.mpr hr
  have ha0 := zero_lt_one.trans ha
  have hk : 0 < r^k := by positivity
  have he : heatKernel (r-(dilate r p).1) (x-(dilate r p).2) =
      w (x/Real.sqrt r) p / Real.sqrt r := by
    change heatKernel (r-r*p.1) (x-Real.sqrt r*p.2) = _
    rw [show r-r*p.1 = r*(1-p.1) by ring,show x-Real.sqrt r*p.2 =
      Real.sqrt r*(x/Real.sqrt r-p.2) by field_simp,scale_heat hr (sub_pos.mpr hp)]
    rfl
  have eq : (r^k)^a / (r^k)^(a*γ) = (r*Real.sqrt r) / (Real.sqrt r)^a := by
    rw [← Real.rpow_mul hr.le,← Real.rpow_mul hr.le,← Real.rpow_sub hr, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hr.le]
    rw [show r*r^(1/2:ℝ) = r^(1+1/2:ℝ) by rw [Real.rpow_add hr,Real.rpow_one],← Real.rpow_sub hr]
    congr 1
    unfold k
    linarith [balance ha hg']
  unfold raw cost
  rw [he]
  have hu : (scaled r k u p : ℝ) = (u (dilate r p) : ℝ) / r^k := by
    simp [scaled,Real.coe_toNNReal _ hk.le]
  have hw : 0 ≤ w (x/Real.sqrt r) p := heatKernel_nonneg _ _
  have hu' : (scaled r k u p : ℝ≥0∞) = ENNReal.ofReal ((u (dilate r p):ℝ) / r^k) := by
    rw [← hu,ENNReal.ofReal_coe_nnreal]
  rw [show scaling a γ = k from rfl,hu',← ENNReal.ofReal_coe_nnreal (p:=u (dilate r p))]
  simp only [ENNReal.ofReal_rpow_of_nonneg hk.le ha0.le,
    ENNReal.ofReal_rpow_of_nonneg hw ha0.le,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg hw hs.le) ha0.le,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg (u (dilate r p))) (mul_pos ha0 hg).le,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg (NNReal.coe_nonneg (u (dilate r p))) hk.le) (mul_pos ha0 hg).le]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  rw [Real.div_rpow hw hs.le,Real.div_rpow (NNReal.coe_nonneg _) hk.le]
  congr 1
  calc
    _ = (r*Real.sqrt r)/(Real.sqrt r)^a *
        ((w (x/Real.sqrt r) p)^a * (u (dilate r p) : ℝ)^(a*γ)) := by ring
    _ = _ := by rw [← eq]; ring

theorem scale_integral {r : ℝ} (hr : 0 < r) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂boxMeasure r) =
      (ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt r)) * ∫⁻ z, f (dilate r z) ∂unitBox := by
  rw [← scale_volume hr,lintegral_smul_measure,lintegral_map hf (measurable_dilate r)]
  rfl

theorem scaled_finite {r j : ℝ} (hr : 0 < r) (hj : 0 < j) (k : ℝ) {u : Slice}
    (hu : Measurable u) (hi : (∫⁻ p, (u p : ℝ≥0∞)^j ∂boxMeasure r) ≠ ⊤) :
    (∫⁻ p, (scaled r k u p : ℝ≥0∞)^j ∂unitBox) ≠ ⊤ := by
  have hk : 0 < r^k := by positivity
  have he (p : ℝ × ℝ) : (scaled r k u p : ℝ≥0∞)^j =
      ENNReal.ofReal ((r^k)⁻¹)^j * (u (dilate r p) : ℝ≥0∞)^j := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hj.le,← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_coe_nnreal (p:=u _), ← ENNReal.ofReal_mul (by positivity)]
    simp [scaled,Real.coe_toNNReal _ hk.le,div_eq_mul_inv,mul_comm]
  rw [scale_integral hr (hu.coe_nnreal_ennreal.pow_const j)] at hi
  have hf := ENNReal.rpow_ne_top_of_nonneg hj.le (ENNReal.ofReal_ne_top (r:=(r^k)⁻¹))
  simp_rw [he]
  rw [lintegral_const_mul' _ _ hf]
  apply ENNReal.mul_ne_top hf
  intro h
  apply hi
  rw [h, ENNReal.mul_top (by positivity)]

theorem scale_clock {a γ r : ℝ} (ha : 1 < a) (hg : 0 < γ) (hg' : γ < 1)
    (hr : 0 < r) (x : ℝ) {u : Slice} (hu : Measurable u) :
    (∫⁻ p, raw a (a*γ) r x u p ∂boxMeasure r) =
    (ENNReal.ofReal (r ^ scaling a γ))^a *
      clock a (a*γ) (x/Real.sqrt r) (scaled r (scaling a γ) u) univ := by
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel (r-p.1) (x-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_fst))
      ?_ measurable_const
    fun_prop
  have hf : Measurable (raw a (a*γ) r x u) :=
    (hm.ennreal_ofReal.pow_const a).mul (hu.coe_nnreal_ennreal.pow_const _)
  unfold clock
  rw [scale_integral hr hf,Measure.restrict_univ,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans ha.le) ENNReal.ofReal_ne_top)]
  apply lintegral_congr_ae
  have hh : ∀ᵐ p ∂unitBox, p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hh] with p hp using scale_cost ha hg hg' hr x u p hp.2
end G17Closed.Weighted
