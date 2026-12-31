import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Unified.Theory13

def mass (D : Finset ℤ) (l : ℝ) (v : ℤ → ℝ) := l * ∑ i ∈ D, v i

def ext0 (D : Finset ℤ) (v : ℤ → ℝ) (i : ℤ) := if i ∈ D then v i else 0

def heat (D : Finset ℤ) (l : ℝ) (v : ℤ → ℝ) (i : ℤ) :=
  (ext0 D v (i - 1) + ext0 D v (i + 1) - 2 * v i) / (2 * l ^ 2)

variable {D : Finset ℤ} {v : ℤ → ℝ} {l R α : ℝ}

theorem translate (D : Finset ℤ) (v : ℤ → ℝ) (k : ℤ) :
    ∑ i ∈ D, ext0 D v (i + k) =
      ∑ j ∈ D, if j - k ∈ D then v j else 0 := by
  calc
    _ = ∑ i ∈ D, ∑ j ∈ D, if i + k = j then v j else 0 := by
      simp [ext0]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [← eq_sub_iff_add_eq]

/-- Missing neighbours each remove one copy of the interior coordinate.
This includes isolated sites and disconnected domains. -/
theorem boundary (D : Finset ℤ) (l : ℝ) (v : ℤ → ℝ) :
    ∑ i ∈ D, heat D l v i =
      ∑ j ∈ D, ((if j + 1 ∈ D then v j else 0) +
        (if j - 1 ∈ D then v j else 0) - 2 * v j) / (2 * l ^ 2) := by
  simp only [heat, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [translate D v 1]
  have h := translate D v (-1)
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h
  rw [h]

theorem heat_nonpos (D : Finset ℤ) (l : ℝ) (hv : ∀ i ∈ D, 0 ≤ v i) :
    ∑ i ∈ D, heat D l v i ≤ 0 := by
  rw [boundary]
  refine Finset.sum_nonpos fun j hj => div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have := hv j hj
  split_ifs <;> linarith

theorem coordinate (hl : 0 < l) (hv : ∀ i ∈ D, 0 ≤ v i)
    (hs : mass D l v ≤ R) {i : ℤ} (hi : i ∈ D) : v i ≤ R / l := by
  rw [le_div_iff₀ hl, mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum hv hi) hl.le) hs

theorem threshold (hl : 0 < l) (ha : 1 < α) (hv : ∀ i ∈ D, 0 ≤ v i)
    (hs : mass D l v ≤ R) {i : ℤ} (hi : i ∈ D) {e : ℝ} (he : e = 0 ∨ e = 1) :
    0 ≤ l * e * v i ^ α ∧ l * e * v i ^ α ≤ l * (R / l) ^ α := by
  have h := hv i hi
  have hb := coordinate hl hv hs hi
  have hR := h.trans hb
  rcases he with rfl | rfl
  · simp only [mul_zero, zero_mul]
    exact ⟨le_rfl, by positivity⟩
  · rw [mul_one]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h hb (by linarith)) hl.le⟩

theorem jump_mass (hl : 0 < l) {i : ℤ} (hi : i ∈ D) (z : ℝ) :
    mass D l (fun j => v j + if i = j then z / l else 0) = mass D l v + z := by
  simp [mass, Finset.sum_add_distrib, hi, mul_add, mul_div_cancel₀ _ hl.ne']

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Nonnegative terminal mass is dominated by the initial mass plus
the compensated jumps. No integrability of the overshoot is assumed. -/
theorem mean_of_balance {S J A : Ω → ℝ} {s : ℝ}
    (hm : AEStronglyMeasurable S P) (hp : 0 ≤ᵐ[P] S)
    (hj : Integrable J P) (ha : Integrable A P)
    (hc : ∫ ω, J ω ∂P = ∫ ω, A ω ∂P)
    (hb : ∀ᵐ ω ∂P, S ω ≤ s + J ω - A ω) :
    Integrable S P ∧ (∫ ω, S ω ∂P) ≤ s := by
  have h : Integrable (fun ω => s + J ω) P := (integrable_const (μ := P) s).add hj
  have hi : Integrable S P := (h.sub ha).mono' hm (by
    filter_upwards [hp, hb] with ω hω hbω
    rw [Real.norm_of_nonneg (show 0 ≤ S ω from hω)]
    exact hbω)
  refine ⟨hi, (integral_mono_ae hi (h.sub ha) hb).trans ?_⟩
  change (∫ ω, s + J ω - A ω ∂P) ≤ s
  rw [integral_sub h ha, integral_add (integrable_const s) hj, hc]
  simp

theorem exit_bound {S : Ω → ℝ} {s : ℝ} {E : Set Ω} (hR : 0 < R)
    (h : E ⊆ {ω | R ≤ S ω}) (hp : 0 ≤ᵐ[P] S)
    (hi : Integrable S P) (hb : ∫ ω, S ω ∂P ≤ s) : P.real E ≤ s / R := by
  rw [le_div_iff₀ hR, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono h) hR.le).trans
    ((mul_meas_ge_le_integral_of_nonneg hp hi R).trans hb)

#print axioms heat_nonpos
#print axioms threshold
#print axioms jump_mass
#print axioms mean_of_balance
#print axioms exit_bound
end Unified.Theory13
