/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Atom.lean. -/
import Unified.Local17.PinActualGate
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint G17Closed.Weighted
open scoped ENNReal NNReal Topology Unified.Conv
noncomputable section
namespace G17Closed.Actual
variable {Ω : Type*} {u : Paths.Field Ω} {r k x c a γ : ℝ}
    {L : Conv.Space →L[ℝ] Output}

theorem atom_pull (hr : 0 < r) (T v : ℝ≥0) (y : ℝ) :
    ∀ᵐ p ∂unitBox, Conv.atom T v y (dilate r p) =
      if (v:ℝ) < r*p.1 ∧ r*p.1 < (T:ℝ)
      then heatKernel (r*p.1 - v) (y - Real.sqrt r*p.2) else 0 :=
  pull_ae hr (ae_mono (box_le r) (Conv.atom_ae T v y))

theorem atom_weight (hr : 0 < r) (hL : Reads r k x c L) (z : ℝ × ℝ)
    (hz : z.1 ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ p ∂unitBox, L (Conv.atom r.toNNReal (r*z.1).toNNReal (Real.sqrt r*z.2)) p =
      (before c).indicator (fun p =>
        quotient x z.1 z.2 p * (heatKernel (r-r*z.1) (Real.sqrt r*x-Real.sqrt r*z.2) / r^k)) p := by
  have hp : ∀ᵐ p ∂unitBox, p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hpos := heatKernel_pos (sub_pos.mpr hz.2) (x-z.2)
  filter_upwards [hp,hL (Conv.atom r.toNNReal (r*z.1).toNNReal (Real.sqrt r*z.2)),
    atom_pull hr r.toNNReal (r*z.1).toNNReal (Real.sqrt r*z.2)] with p h h' he
  rw [h']
  by_cases hc : p ∈ before c
  · rw [indicator_of_mem hc,indicator_of_mem hc,he,Real.coe_toNNReal _ (mul_pos hr hz.1).le,
      Real.coe_toNNReal _ hr.le, quotient]
    by_cases hv : z.1 < p.1
    · rw [ite_eq_left (And.intro (mul_lt_mul_of_pos_left hv hr)
        ((mul_lt_mul_of_pos_left h.2 hr).trans_eq (mul_one _))),← mul_sub,← mul_sub,
        scale_heat hr (sub_pos.mpr hv),← neg_sub p.2 z.2,heatKernel_neg,
        show r-r*z.1 = r*(1-z.1) by ring,← mul_sub,scale_heat hr (sub_pos.mpr hz.2)]
      field_simp
    · rw [ite_eq_right (fun h => hv ((mul_lt_mul_iff_right₀ hr).mp h.1))]
      have he' : heatKernel (p.1-z.1) (p.2-z.2) = 0 := by
        rw [heatKernel,ite_eq_right (not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hv)))]
      simp [he']
  rw [indicator_of_notMem hc,indicator_of_notMem hc]

def inputSize (u : Paths.Field Ω) (γ r k x : ℝ) (ω : Ω) (z : ℝ × ℝ) :=
  ENNReal.ofReal (heatKernel (r-r*z.1) (Real.sqrt r*x-Real.sqrt r*z.2) / r^k) *
    ENNReal.ofReal ((field u ω (dilate r z) : ℝ)^γ)

theorem weighted_size (hr : 0 < r) (hL : Reads r k x c L) (γ : ℝ)
    (u : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ) (hz : z.1 ∈ Ioo (0:ℝ) 1) :
    ‖L (Conv.integrand r.toNNReal γ u (r*z.1).toNNReal ω (Real.sqrt r*z.2))‖ₑ ≤
      l2 (fun p => ENNReal.ofReal (quotient x z.1 z.2 p)) * inputSize u γ r k x ω z := by
  let A := Conv.atom r.toNNReal (r*z.1).toNNReal (Real.sqrt r*z.2)
  let b := heatKernel (r-r*z.1) (Real.sqrt r*x-Real.sqrt r*z.2) / r^k
  have hb : 0 ≤ b := div_nonneg (heatKernel_nonneg _ _) (by positivity)
  have hq (p) : 0 ≤ quotient x z.1 z.2 p :=
    div_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)) (heatKernel_nonneg _ _)
  have hn : ‖L A‖ₑ ≤ l2 (fun p => ENNReal.ofReal (quotient x z.1 z.2 p)) * ENNReal.ofReal b := by
    rw [output_norm]
    have he : l2 (fun p => ENNReal.ofReal (quotient x z.1 z.2 p)) * ENNReal.ofReal b =
        l2 (fun p => ENNReal.ofReal (quotient x z.1 z.2 p) * ENNReal.ofReal b) := by
      unfold l2
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul]
      norm_num
    rw [he]
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 1/2)
    apply lintegral_mono_ae
    filter_upwards [atom_weight hr hL z hz] with p h
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 2)
    dsimp only [A]
    rw [h]
    by_cases hc : p ∈ before c
    · rw [indicator_of_mem hc,Real.eNorm_of_nonneg (mul_nonneg (hq _) hb),ENNReal.ofReal_mul (hq _)]
    simp [hc]
  rw [Conv.integrand,map_smul,eNorm_smul,Real.eNorm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) γ),
    mul_comm,inputSize,← mul_assoc]
  exact mul_le_mul_left hn _

theorem size_cost (ha : 1 < a) (hg : 0 < γ) (hg' : γ < 1) (hr : 0 < r)
    (x : ℝ) (u : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ) (hz : z.1 < 1) :
    ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt r) * inputSize u γ r (scaling a γ) x ω z ^ a =
      cost a (a*γ) x (row u r (scaling a γ) ω) z := by
  have ha' := zero_lt_one.trans ha
  have hs := Real.sqrt_pos.mpr hr
  let d := ENNReal.ofReal (r^scaling a γ)
  have hd : d^a ≠ 0 := by unfold d; positivity
  have hd' : d^a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha'.le ENNReal.ofReal_ne_top
  have he := scale_cost ha hg hg' hr (Real.sqrt r*x) (field u ω) z hz
  rw [mul_div_cancel_left₀ _ hs.ne'] at he
  apply (ENNReal.mul_right_inj hd hd').mp
  change d^a * _ = d^a * cost a (a*γ) x (scaled r (scaling a γ) (field u ω)) z
  rw [← he,mul_left_comm,← ENNReal.mul_rpow_of_nonneg _ _ ha'.le]
  unfold inputSize
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ scaling a γ),
    mul_div_cancel₀ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ ha'.le,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg.le,ENNReal.ofReal_coe_nnreal,
    ← ENNReal.rpow_mul,mul_comm γ]
  rfl
end G17Closed.Actual
