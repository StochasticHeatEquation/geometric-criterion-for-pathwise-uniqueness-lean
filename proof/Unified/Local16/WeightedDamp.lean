import Unified.Local16.WeightedAtom
import Unified.Local16.Predictable
import Unified.ConvIntegrand

/-! Coefficients in v2 short-spatial-control-proof, lines 27–30 and 77–85.
The signs here are algebraic. No mild representation is postulated. -/
open MeasureTheory Set Filter SheTheorem Unified Unified.Conv Unified.Stable
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} (c : Control a) {D : ℝ} {T s : ℝ≥0}

def decay (s : ℝ≥0) := Real.exp (-c.K * (s:ℝ) / c.δ)

theorem decay_pos (s : ℝ≥0) : 0 < c.decay s := Real.exp_pos _

theorem decay_le (s : ℝ≥0) : c.decay s ≤ 1 := by
  have hK := (abs_nonneg _).trans (c.bounded 0)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) s.val_nonneg) c.duration.le)

theorem damped_coefficient (s : ℝ≥0) (x : ℝ≥0) :
    c.decay s * (x:ℝ)^c.γ ≤ (c.decay s * (x:ℝ))^c.γ := by
  rw [Real.mul_rpow (c.decay_pos s).le (NNReal.coe_nonneg x)]
  exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one
    (c.decay_pos s).le (c.decay_le s) c.admissible.2.le) (Real.rpow_nonneg (NNReal.coe_nonneg x) _)

theorem damped_correction {l : ℝ} (hl : 0 < l) (s : ℝ≥0) (y : ℝ) (x : ℝ≥0)
    {f : ℝ} (hf : 0 ≤ f) :
    (∫ z, (c.decay s * f) * (x:ℝ)^c.γ * max z 0 *
      tilt a c.δ c.N c.γ l (c.A y) (x:ℝ) z ∂marks a)
      - (c.decay s * f) * (c.K * (x:ℝ) / c.δ) ≤ 0 := by
  rw [(drift_mark a hl c.δ c.N c.γ (c.A y) (c.decay s * f) (NNReal.coe_nonneg x)).2,
    sub_nonpos]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (c.decay_pos s).le hf)
  split_ifs
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (c.bounded y)) (NNReal.coe_nonneg x)) c.duration.le
  · exact div_nonneg (mul_nonneg ((abs_nonneg _).trans (c.bounded y)) (NNReal.coe_nonneg x))
      c.duration.le

variable {Ω : Type*} {u : Paths.Field Ω}

def weightedInput (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (u : Paths.Field Ω)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) : Space :=
  c.decay s • Weighted.weight hD hT (Conv.integrand T c.γ u s ω y)

theorem weighted_pred [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    (hD : 4 ≤ D) (hT : (T:ℝ) < 1)
    (hu : Paths.PredictableField F.predictable u) :
    Tail.Pred F (c.weightedInput hD hT u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have hi : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      Conv.integrand T c.γ u p.1.1 p.1.2 p.2) := integrand_pred hu T c.γ
  have he : Measurable c.decay := by unfold decay; fun_prop
  exact (he.comp ht).smul ((Weighted.weight hD hT).continuous.measurable.comp hi)

theorem weighted_norm (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (hs : s ≤ T)
    (u : Paths.Field Ω) (ω : Ω) (y : ℝ) :
    ‖c.weightedInput hD hT u s ω y‖ ≤
      Weighted.C * heatKernel (D/2-s) y * (c.decay s * (u s ω y : ℝ))^c.γ := by
  rw [weightedInput, Conv.integrand, map_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (c.decay_pos s).le, Real.norm_of_nonneg
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _), ← mul_assoc, mul_comm]
  exact mul_le_mul (Weighted.weight_atom hD hT hs y) (c.damped_coefficient s (u s ω y))
    (mul_nonneg (c.decay_pos s).le (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
    (mul_nonneg Weighted.C_nonneg (heatKernel_nonneg _ _))

theorem weighted_power (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (hs : s ≤ T)
    (u : Paths.Field Ω) (ω : Ω) (y : ℝ) :
    let j := a.val * c.γ
    let w := heatKernel (D/2-s) y
    let v := c.decay s * (u s ω y : ℝ)
    ‖c.weightedInput hD hT u s ω y‖^a.val ≤ Weighted.C^a.val * (w^(a.val-j) * (w*v)^j) := by
  intro j w v
  have ha := zero_lt_one.trans a.property.1
  have hw : 0 ≤ w := heatKernel_nonneg _ _
  have hv : 0 ≤ v := mul_nonneg (c.decay_pos s).le (NNReal.coe_nonneg _)
  apply (Real.rpow_le_rpow (norm_nonneg _) (c.weighted_norm hD hT hs u ω y) ha.le).trans_eq
  change (Weighted.C * w * v^c.γ)^a.val = _
  rw [Real.mul_rpow (mul_nonneg Weighted.C_nonneg hw) (Real.rpow_nonneg hv _),
    Real.mul_rpow Weighted.C_nonneg hw, ← Real.rpow_mul hv, mul_comm c.γ a.val,
    Real.mul_rpow hw hv, ← mul_assoc (w ^ (a.val-j)), ← Real.rpow_add' hw
      (by linarith : a.val-j+j ≠ 0), sub_add_cancel, mul_assoc]

end Unified.Local16.Control
