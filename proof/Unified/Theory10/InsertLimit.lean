import Unified.Theory10.InsertPast

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
namespace Inserts
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {i j : Fin n} {ω : Ω} {B : ℝ≥0}

/-- If the mass fits, including zero mass, keep the original measure.
The other branch only divides by a strictly positive number. -/
def takeMass (b : ℝ≥0) (μ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  if μ.mass ≤ b then μ else (b / μ.mass) • μ

theorem take_zero (b : ℝ≥0) (μ : FiniteMeasure ℝ) (hz : μ.mass = 0) :
    takeMass b μ = 0 := by simp [((μ.mass_zero_iff).mp hz),takeMass]

theorem take_amount (b : ℝ≥0) (μ : FiniteMeasure ℝ) :
    (takeMass b μ).mass = min μ.mass b := by
  unfold takeMass
  split
  · next h => exact (min_eq_left h).symm
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    change ((b / μ.mass) • μ) univ = b
    rw [smul_apply,smul_eq_mul]
    exact div_mul_cancel₀ b (ne_of_gt (lt_of_le_of_lt bot_le (lt_of_not_ge h)))

theorem take_le (b : ℝ≥0) (μ : FiniteMeasure ℝ) :
    (takeMass b μ).toMeasure ≤ μ.toMeasure := by
  unfold takeMass
  split
  · exact le_rfl
  next h =>
    have hp : 0 < μ.mass := lt_of_le_of_lt bot_le (lt_of_not_ge h)
    have he : b / μ.mass ≤ 1 := (div_le_one hp).mpr (le_of_not_ge h)
    intro s
    rw [FiniteMeasure.toMeasure_smul,smul_apply,ENNReal.smul_def,smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (by exact_mod_cast he)

theorem take_known {b : Ω → ℝ≥0} {μ : Ω → FiniteMeasure ℝ}
    (hb : Measurable b) (hm : Measurable μ) :
    Measurable fun ω => takeMass (b ω) (μ ω) := by
  have hx : Measurable fun ω => (μ ω).mass := mass_known.comp hm
  apply Measurable.ite (measurableSet_le hx hb) hm
  have ha : Measurable fun ω => b ω / (μ ω).mass := hb.div hx
  have hc : Measurable (fun ω => (b ω / (μ ω).mass) • (μ ω).toMeasure) := by
    apply Measure.measurable_measure.mpr
    intro s hs
    simp only [smul_apply,ENNReal.smul_def,smul_eq_mul]
    exact ha.coe_nnreal_ennreal.mul ((Measure.measurable_coe hs).comp hm.subtypeVal)
  exact hc.subtype_mk

def limit (B : ℝ≥0) : Inserts F n where
  time := I.time
  stop := I.stop
  mass i ω := takeMass (B - I.prior i ω) (I.mass i ω)
  known i := by
    have hh : Measurable[(I.stop i).measurableSpace] (fun _ : Ω => B) := measurable_const
    exact @take_known Ω (I.stop i).measurableSpace _ _ (hh.sub (I.prior_known i)) (I.known i)

theorem limit_le (B : ℝ≥0) (i : Fin n) (ω : Ω) :
    ((I.limit B).mass i ω).toMeasure ≤ (I.mass i ω).toMeasure := take_le _ _

theorem limit_support (B : ℝ≥0) {s : Set ℝ} (h : ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ s) :
    ∀ᵐ x ∂((I.limit B).mass i ω).toMeasure, x ∈ s :=
  h.filter_mono (ae_mono (I.limit_le B i ω))

theorem limit_same (h : I.prior i ω + (I.mass i ω).mass ≤ B) :
    (I.limit B).mass i ω = I.mass i ω := by
  have hl : (I.mass i ω).mass ≤ B - I.prior i ω := by
    rw [add_comm] at h
    exact le_tsub_of_add_le_right h
  exact ite_eq_left hl

end Inserts
end Unified.Theory10
