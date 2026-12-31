import Unified.Local16.ExpHolder
import Unified.Local16.ExpCancel
import Unified.Local16.TiltUniform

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

def probeCost (c : Control a) (b L : ℝ) := jetCost c.K L b * 2 * Real.exp c.K

theorem probeCost_nn (c : Control a) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    0 ≤ c.probeCost b L := mul_nonneg (mul_nonneg (jetCost_nn _ hL hb) (by norm_num)) (Real.exp_pos _).le

theorem undo_power (c : Control a) {s : ℝ≥0} (hs : (s:ℝ) ≤ c.δ) (v : ℝ≥0) :
    (v:ℝ)^c.γ ≤ Real.exp c.K * (c.decay s * (v:ℝ))^c.γ := by
  have hK := (abs_nonneg _).trans (c.bounded 0)
  have hγ := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans c.admissible.1
  have hv := NNReal.coe_nonneg v
  have hh := le_mul_of_one_le_left hv (c.decay_lower hs)
  rw [mul_assoc] at hh
  apply (Real.rpow_le_rpow hv hh hγ).trans
  rw [Real.mul_rpow (Real.exp_pos _).le (mul_nonneg (c.decay_pos _).le hv)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (Real.one_le_exp_iff.mpr hK) c.admissible.2.le)
    (Real.rpow_nonneg (mul_nonneg (c.decay_pos _).le hv) _)

structure Probe (c : Control a) (d b L : ℝ) (φ : Mild.Family) : Prop where
  bnn : 0 ≤ b
  Lnn : 0 ≤ L
  bound : ∀ s ∈ Icc 0 c.δ, s ≤ 1 → ∀ y, |φ s y| ≤ jetCost c.K L b * (2 * Weighted.w d (s,y))

theorem Profile.probe (h : Profile c d b L g) (hd : 16 ≤ d) :
    Probe c d b L (c.expTest g) := by
  refine ⟨h.bnn,h.Lnn,fun s hs ht y => ?_⟩
  have hj := h.jet hs y
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
    (hj.trans (mul_le_mul_of_nonneg_left (Weighted.third_weight hd hs.1 ht y)
      (jetCost_nn _ h.Lnn h.bnn))))

omit m in
theorem Probe.input_bound (h : Probe c d b L φ) (_hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (u : Paths.Field Ω) (ω : Ω) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (y : ℝ) :
    ‖testInput c.γ u (Mild.onTime T φ) ω s.toNNReal y‖ ≤
      c.probeCost b L * Weighted.w d (s,y) *
        (c.decay s.toNNReal * (u s.toNNReal ω y : ℝ)) ^ c.γ := by
  have hi : s.toNNReal ∈ Ioc 0 T :=
    ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2.le⟩
  have ht := hs.2.le.trans hδ
  have hf := h.bound s ⟨hs.1.le,ht⟩ (hs.2.le.trans hT.le) y
  have hm := c.undo_power (s := s.toNNReal) (by rw [Real.coe_toNNReal _ hs.1.le]; exact ht)
    (u s.toNNReal ω y)
  rw [testInput,Mild.onTime,indicator_of_mem hi,Real.coe_toNNReal _ hs.1.le,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  exact (mul_le_mul hf hm (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    ((abs_nonneg _).trans hf)).trans_eq (by unfold probeCost; ring)

omit m in
theorem Probe.input_power (h : Probe c d b L φ) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (u : Paths.Field Ω) (ω : Ω) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (y : ℝ) :
    let j := a.val * c.γ
    ‖testInput c.γ u (Mild.onTime T φ) ω s.toNNReal y‖ₑ ^ a.val ≤
      ENNReal.ofReal (c.probeCost b L ^ a.val) *
        (c.weightedField d u ω (s,y)^j * ENNReal.ofReal (Weighted.w d (s,y))^(a.val-j)) := by
  intro j
  have ha := zero_lt_one.trans a.property.1
  have hj := mul_pos ha ((one_div_pos.mpr ha).trans_le c.admissible.1)
  have hja := mul_lt_of_lt_one_right ha c.admissible.2
  have hw : 0 ≤ Weighted.w d (s,y) := heatKernel_nonneg _ _
  have hv := mul_nonneg (c.decay_pos s.toNNReal).le (NNReal.coe_nonneg (u s.toNNReal ω y))
  have hc := c.probeCost_nn h.bnn h.Lnn
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le]
  apply (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
    (h.input_bound hd hT hδ u ω hs y) ha.le)).trans_eq
  simp only [weightedField]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw hv) hj.le,
    ENNReal.ofReal_rpow_of_nonneg hw (sub_nonneg.mpr hja.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hw hv) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc _),Real.mul_rpow (mul_nonneg hc hw)
      (Real.rpow_nonneg hv _),Real.mul_rpow hc hw,← Real.rpow_mul hv,mul_comm c.γ a.val,
    mul_comm ((_ * _) ^ j),Real.mul_rpow hw hv,← mul_assoc (_ ^ (a.val-j)),
    ← Real.rpow_add' hw (by unfold j; linarith : a.val-j+j ≠ 0),sub_add_cancel,mul_assoc]

omit m in
theorem Profile.input_bound (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (u : Paths.Field Ω) (ω : Ω) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (y : ℝ) :
    ‖testInput c.γ u (Mild.onTime T (c.expTest g)) ω s.toNNReal y‖ ≤
      c.probeCost b L * Weighted.w d (s,y) *
        (c.decay s.toNNReal * (u s.toNNReal ω y : ℝ)) ^ c.γ := (h.probe hd).input_bound hd hT hδ u ω hs y

omit m in
theorem Profile.input_power (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (u : Paths.Field Ω) (ω : Ω) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (y : ℝ) :
    let j := a.val * c.γ
    ‖testInput c.γ u (Mild.onTime T (c.expTest g)) ω s.toNNReal y‖ₑ ^ a.val ≤
      ENNReal.ofReal (c.probeCost b L ^ a.val) *
        (c.weightedField d u ω (s,y)^j * ENNReal.ofReal (Weighted.w d (s,y))^(a.val-j)) := (h.probe hd).input_power hd hT hδ u ω hs y

end Unified.Local16.Control
