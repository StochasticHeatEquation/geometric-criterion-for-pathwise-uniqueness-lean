import Unified.Local16.ExpKernel

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

def flux (c : Control a) (d : ℝ) (u : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  ∫⁻ p, c.weightedField d u ω p * ENNReal.ofReal (heatKernel (2*d) p.2) ∂Weighted.strip 0 T

def heatLoss (c : Control a) (X : Paths.Process Ω) (g : ℝ → ℝ) (T : ℝ≥0) (ω : Ω) :=
  ∫⁻ s in Ioc (0:ℝ) T, ‖1/2 * pair (X s.toNNReal ω) (Mild.spaceDeriv (c.expTest g) s)‖ₑ

def heatPrice (c : Control a) (d b L : ℝ) :=
  jetCost c.K L b * Weighted.heatCost d * Real.exp c.K

theorem heatPrice_nn (c : Control a) (d : ℝ) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    0 ≤ c.heatPrice d b L :=
  mul_nonneg (mul_nonneg (jetCost_nn _ hL hb) (Weighted.heatCost_nn _)) (Real.exp_pos _).le

omit m in
theorem Profile.heat_point (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (u : Paths.Field Ω) (ω : Ω) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (y : ℝ) :
    ‖Mild.spaceDeriv (c.expTest g) s y * (u s.toNNReal ω y : ℝ)‖ₑ ≤
      ENNReal.ofReal (c.heatPrice d b L) *
        (c.weightedField d u ω (s,y) * ENNReal.ofReal (heatKernel (2*d) y)) := by
  have ht := hs.2.le.trans hδ
  have hj := h.jet (show s ∈ Icc 0 c.δ from ⟨hs.1.le,ht⟩) y
  have hv := NNReal.coe_nonneg (u s.toNNReal ω y)
  have hw : 0 ≤ Weighted.w d (s,y) := heatKernel_nonneg _ _
  have hf := (le_add_of_nonneg_left (by positivity)).trans hj
  have hm := c.decay_lower (s := s.toNNReal) (by rw [Real.coe_toNNReal _ hs.1.le]; exact ht)
  have hp := hf.trans (mul_le_mul_of_nonneg_left
    (Weighted.third_product hd hs.1.le (hs.2.trans hT).le y) (jetCost_nn _ h.Lnn h.bnn))
  rw [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg hv,weightedField,
    ← ENNReal.ofReal_mul (mul_nonneg hw (mul_nonneg (c.decay_pos _).le hv)),
    ← ENNReal.ofReal_mul (c.heatPrice_nn d h.bnn h.Lnn)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul hp (le_mul_of_one_le_left hv hm)
    hv ((abs_nonneg _).trans hp)).trans_eq (by unfold heatPrice; ring))

theorem Profile.heat_bound (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (hu : Paths.PredictableField F.predictable u) (ω : Ω)
    (hp : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ f : ℝ → ℝ,
      pair (X s.toNNReal ω) f = ∫ y, f y * (u s.toNNReal ω y : ℝ)) :
    c.heatLoss X g T ω ≤ ENNReal.ofReal (c.heatPrice d b L) * c.flux d u T ω := by
  have hv : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (heatKernel (2*d) p.2)) :=
    ((continuous_heatKernel (by linarith : 0 < 2*d)).measurable.comp measurable_snd).ennreal_ofReal
  have hm : Measurable (fun p : ℝ × ℝ => c.weightedField d u ω p *
      ENNReal.ofReal (heatKernel (2*d) p.2)) := (c.weightedField_meas d hu ω).mul hv
  rw [heatLoss,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,flux,Weighted.strip,
    lintegral_prod _ hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hp
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hp] with s hs he
  rw [he,eNorm_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hh : ‖(1:ℝ)/2‖ₑ ≤ 1 := by rw [Real.eNorm_of_nonneg (by norm_num),ENNReal.ofReal_le_one]; norm_num
  exact (mul_le_of_le_one_left' hh).trans ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono (h.heat_point hd hT hδ u ω hs)))

theorem noiseExponent_le (c : Control a) : c.noiseExponent ≤ 1/2 := by
  have ha := zero_lt_one.trans a.property.1
  have hj : 1 ≤ a.val * c.γ := (div_le_iff₀' ha).mp c.admissible.1
  exact (div_le_iff₀ ha).mpr (by linarith [a.property.1])

theorem flux_bound (c : Control a) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    c.flux d u T ω ≤ Weighted.l2 T (c.weightedField d u ω) *
      (Weighted.sliceCost d * ENNReal.ofReal T ^ c.noiseExponent) := by
  apply (Weighted.pair_strip (by linarith : 0 < d) T (c.weightedField_meas d hu ω)).trans
  exact mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_ge
    (ENNReal.ofReal_le_one.mpr hT.le) c.noiseExponent_le) _) _

end Unified.Local16.Control
