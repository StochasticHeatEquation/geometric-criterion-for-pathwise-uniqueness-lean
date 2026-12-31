import OB28LocalSpan

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

def zoomSet (A : Set ℝ) (i : ℕ) := {y : ℝ | Real.sqrt (zoomSpan i) * y ∈ A}

theorem zoom_order {i : ℕ} (h : i ≤ J) : zoomSpan J ≤ zoomSpan i := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply NNReal.coe_le_coe.mpr
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) h)

theorem zoom_regularization {i : ℕ} (hi : i ≤ J) (hk : 0 ≤ k)
    {ξ η R : ℝ} (hξ : 0 < ξ) (hη : ξ ≤ η * zoomSpan J ^ k) {A : Set ℝ}
    (hA : Set.Icc (-R) R ⊆ A) :
    0 < ξ / zoomSpan i ^ k ∧ ξ / zoomSpan i ^ k ≤ η ∧ Set.Icc (-R) R ⊆ zoomSet A i := by
  have hp := span_pos i
  have hn : 0 < η := pos_of_mul_pos_left (hξ.trans_le hη)
    (Real.rpow_nonneg (span_pos J).le _)
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (hη.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (span_pos J).le (zoom_order hi) hk) hn.le)),?_⟩
  intro y hy
  apply hA
  apply abs_le.mp
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg y) (Real.sqrt_le_one.mpr (span_le_one i))).trans
    (abs_le.mpr hy)

def zoomHeight (Y : Paths.Process Ω) (J i : ℕ) (k : ℝ) (w : Ω) :=
  zoomSpan i ^ (-k) * (baseHeat (Y (meshTime J i) w) (64*zoomSpan i)).toReal

def zoomProfile (X Y : Paths.Process Ω) (J i : ℕ) (w : Ω) :=
  (normalized X Y (meshTime J i) squareCost w).toReal / zoomSpan i

omit m in
theorem zoom_height_eq (Y : Paths.Process Ω) (J i : ℕ) (k : ℝ) (w : Ω) :
    zoomHeight Y J i k w = 2^k * heightAt Y J k i w := by
  have hp : 0 ≤ (meshScale i : ℝ) := NNReal.coe_nonneg _
  have he : 64*zoomSpan i = 32*(meshScale i:ℝ) := by unfold zoomSpan; ring
  unfold zoomHeight
  rw [he,zoomSpan,Real.div_rpow hp (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul]
  unfold heightAt baseHeat
  ring

omit m in
theorem zoom_profile_eq (X Y : Paths.Process Ω) (J i : ℕ) (w : Ω) :
    zoomProfile X Y J i w = 2 * momentAt X Y J squareCost i w := by
  unfold zoomProfile zoomSpan momentAt
  rw [div_div_eq_mul_div]
  ring

end SHEUnified.DC30
end
#check SHEUnified.DC30.zoom_order
#print axioms SHEUnified.DC30.zoom_order
#check SHEUnified.DC30.zoom_regularization
#print axioms SHEUnified.DC30.zoom_regularization
#check SHEUnified.DC30.zoom_height_eq
#print axioms SHEUnified.DC30.zoom_height_eq
#check SHEUnified.DC30.zoom_profile_eq
#print axioms SHEUnified.DC30.zoom_profile_eq
