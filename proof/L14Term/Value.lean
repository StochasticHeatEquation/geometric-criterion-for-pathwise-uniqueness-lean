import L14Term.Varying
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open scoped NNReal ENNReal
open SHEClosed.Conditional
namespace SHEUnified.L14Amplitude
variable {α γ x u v s t : ℝ}


variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
set_option maxHeartbeats 200000


def value (α γ : ℝ) (n : ℕ) (y : ℝ) (w : ℝ≥0) :=
  (coefficient (.power (α:=α)) γ (n+2) y w).toReal ^ α

def mass (u : ℝ≥0) := (u:ℝ) + (u:ℝ)^2

theorem value_meas (α γ : ℝ) (n : ℕ) {y : E → ℝ} {w : E → ℝ≥0}
    (my : Measurable y) (mw : Measurable w) :
    Measurable (fun z => value α γ n (y z) (w z)) := by
  unfold value coefficient
  dsimp only
  apply Measurable.pow_const
  apply Measurable.ennreal_toReal
  apply Measurable.ite (measurableSet_le (continuous_abs.measurable.comp my) measurable_const) _ measurable_const
  apply Measurable.ennreal_ofReal
  fun_prop

theorem power_major (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : ℝ≥0) : (w:ℝ) ^ (α*γ) ≤ mass w := by
  have pa := zero_lt_one.trans ha.1
  have j : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ pa).mp hg.1
  have h : α*γ ≤ 2 := (mul_le_of_le_one_right pa.le hg.2.le).trans ha.2
  unfold mass
  rcases eq_or_ne (w:ℝ) 0 with e|e
  · rw [e,Real.zero_rpow (by linarith : α*γ ≠ 0)]
    norm_num
  rcases le_total (w:ℝ) 1 with l|l
  · have b := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne w.val_nonneg e.symm) l j
    rw [Real.rpow_one] at b
    exact b.trans (le_add_of_nonneg_right (sq_nonneg _))
  have b := Real.rpow_le_rpow_of_exponent_le l h
  rw [Real.rpow_two] at b
  exact b.trans (le_add_of_nonneg_left w.val_nonneg)

theorem value_bounds (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (n : ℕ) (y : ℝ) (w : ℝ≥0) :
    0 ≤ value α γ n y w ∧ value α γ n y w ≤ mass w := by
  have pa := zero_lt_one.trans ha.1
  have pg := (one_div_pos.mpr pa).trans_le hg.1
  have u : 0 ≤ (w:ℝ) := w.val_nonneg
  unfold value
  refine ⟨Real.rpow_nonneg ENNReal.toReal_nonneg _,le_trans ?_ (power_major ha hg w)⟩
  rw [mul_comm α γ,Real.rpow_mul u]
  apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ pa.le
  unfold coefficient
  dsimp only
  split_ifs
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
      (le_add_of_nonneg_left (by positivity)) pg.le))]
    apply sub_le_iff_le_add.mpr
    exact (Real.rpow_add_le_add_rpow (by positivity) (by positivity) pg.le hg.2.le).trans
      (add_le_add (Real.rpow_le_rpow (by positivity) (min_le_left ..) pg.le) le_rfl)
  rw [ENNReal.toReal_zero]
  exact Real.rpow_nonneg u γ

theorem mass_meas {w : E → ℝ≥0} (mw : Measurable w) : Measurable (fun z => mass (w z)) := by
  unfold mass
  fun_prop

theorem value_L1 (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {y : E → ℝ} {w : ℕ → E → ℝ≥0} {W : E → ℝ≥0}
    (my : Measurable y) (mw : ∀ n, Measurable (w n)) (mW : Measurable W)
    (iw : ∀ n, Integrable (fun z => mass (w n z)) μ)
    (iW : Integrable (fun z => mass (W z)) μ)
    (hw : ∀ᵐ z ∂μ, Tendsto (fun n => (w n z:ℝ)) atTop (𝓝 (W z:ℝ)))
    (total : Tendsto (fun n => ∫ z, mass (w n z) ∂μ) atTop (𝓝 (∫ z, mass (W z) ∂μ))) :
    Tendsto (fun n => ∫ z, |value α γ n (y z) (w n z) - (W z:ℝ)^(α*γ)| ∂μ)
      atTop (𝓝 0) := by
  have pa := zero_lt_one.trans ha.1
  have pg := (one_div_pos.mpr pa).trans_le hg.1
  let B := fun n z => mass (w n z) + mass (W z)
  let g := fun z => mass (W z) + mass (W z)
  have mR : Measurable (fun z => (W z:ℝ)^(α*γ)) := by fun_prop
  refine varying_bound (B:=B) (g:=g) (fun n =>
    continuous_abs.measurable.comp ((value_meas α γ n my (mw n)).sub mR))
    (fun n => (mass_meas (mw n)).add (mass_meas mW))
    ((mass_meas mW).add (mass_meas mW)) (fun n => (iw n).add iW) (iW.add iW)
    (fun z => by unfold g mass; positivity) ?_ ?_ ?_ ?_
  · intro n z
    obtain ⟨lo,hi⟩ := value_bounds ha hg n (y z) (w n z)
    refine ⟨abs_nonneg _,(abs_sub ..).trans ?_⟩
    rw [abs_of_nonneg lo,abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ (W z:ℝ) from (W z).val_nonneg) _)]
    exact add_le_add hi (power_major ha hg _)
  · filter_upwards [hw] with z hz
    have l := ((cap_limit (α:=α) hz pg (y z)).rpow_const (Or.inr pa.le))
    rw [← Real.rpow_mul (show 0 ≤ (W z:ℝ) from (W z).val_nonneg),mul_comm γ α] at l
    simpa only [value,sub_self,abs_zero] using
      (l.sub (tendsto_const_nhds (x:=(W z:ℝ)^(α*γ)))).abs
  · filter_upwards [hw] with z hz
    exact (hz.add (hz.pow 2)).add tendsto_const_nhds
  · unfold B g
    simp only [integral_add (iw _) iW,integral_add iW iW]
    exact total.add tendsto_const_nhds

end SHEUnified.L14Amplitude
end
#print axioms SHEUnified.L14Amplitude.value_L1
