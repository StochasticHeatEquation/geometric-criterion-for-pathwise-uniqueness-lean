import OrdinaryControls
import OrdinaryTable
import Rows

open MeasureTheory Real Finset Unified.Theory06 Unified.Local19 SHEUnified.R1
open CertOrdinary
noncomputable section
namespace CertZero
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def at19 (b : ℕ → ℝ) : Fin 20 → ℝ := fun i => b i.val

theorem value_curve (b : ℕ → ℝ) (v : ℝ) :
    bernsteinValue (N := 19) (at19 b) v = curve 19 v b := by
  rw [binomial, ← Fin.sum_univ_eq_sum_range]
  unfold bernsteinValue
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem small_shift {d : ℕ → ℝ} {v M s : ℝ} (hv : UnitPt v) (hs : 0 ≤ s)
    (hm : 0 ≤ M) (hd : d 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ 19 → 19*|d i|/(i:ℝ) ≤ M) :
    |paperShift (N := 19) (at19 d) v s| ≤ v * exp s * M := by
  let D := 1-v+v*exp s
  have hv0 := hv.1
  have hD : 1 ≤ D := by
    unfold D
    nlinarith [Real.one_le_exp_iff.mpr hs]
  have hD' : 0 < D := by linarith
  have he : 0 ≤ v*exp s := by positivity
  have hu : UnitPt (v*exp s/D) :=
    ⟨div_nonneg he hD'.le, (div_le_iff₀ hD').mpr (by unfold D; linarith [hv.2])⟩
  have hi : D⁻¹ ^ 6 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hD)
  unfold paperShift
  rw [abs_mul,value_curve]
  change |D⁻¹ ^ 6| * |curve 19 (v*exp s/D) d| ≤ _
  rw [abs_of_nonneg (by positivity : 0 ≤ D⁻¹ ^ 6)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans
    ((zero_derivative_controls hu d hd h).trans
      (mul_le_mul_of_nonneg_right (div_le_self he hD) hm))

theorem small_transform {d : ℕ → ℝ} {x β v M : ℝ} (hv : UnitPt v)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval)
    (hm : 0 ≤ M) (hd : d 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ 19 → 19*|d i|/(i:ℝ) ≤ M) :
    |paperTransform (N := 19) (at19 d) v x β| ≤ 6*v*M := by
  obtain ⟨_,_,hi,hh⟩ := paper_kernel_moments hx hb
  have hp := hv.1
  have hmaj : ∀ᵐ s ∂volume.restrict (Set.Ioi (0:ℝ)),
      ‖paperKernel x β s * paperShift (N := 19) (at19 d) v s‖ ≤
        exp s * |paperKernel x β s| * (v*M) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (small_shift hv (le_of_lt hs) hm hd h)
      (abs_nonneg (paperKernel x β s))).trans_eq (by ring)
  have hh' := norm_integral_le_of_norm_le (Integrable.mul_const hi (v*M)) hmaj
  rw [Real.norm_eq_abs,integral_mul_const] at hh'
  exact hh'.trans ((mul_le_mul_of_nonneg_right hh.le (mul_nonneg hp hm)).trans_eq (by ring))

def R (b d : ℕ → ℝ) (v x β : ℝ) :=
  bernsteinValue (N := 19) (at19 b) v - paperTransform (N := 19) (at19 d) v x β

theorem zero_R {b d : ℕ → ℝ} {x β v u M L : ℝ} (hv : UnitPt v) (hu : v ≤ u)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval)
    (hm : 0 ≤ M) (hd : d 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ 19 → 19*|d i|/(i:ℝ) ≤ M)
    (hl : 0 ≤ L) (hL : ∀ i < 19, |b (i+1)-b i| ≤ L) :
    |R b d v x β - R b d 0 x β| ≤ 19*u*(|b 1-b 0|+38*u*L) + 6*u*M := by
  have hz := small_transform (v := 0) ⟨le_rfl,zero_le_one⟩ hx hb hm hd h
  have he := small_transform hv hx hb hm hd h
  have he' := zero_polynomial hv hu hl b hL
  have hs : 6*v*M ≤ 6*u*M := by gcongr
  unfold R
  rw [value_curve,value_curve]
  rw [abs_le] at hz he he' ⊢
  constructor <;> linarith

#print axioms value_curve
#print axioms small_shift
#print axioms small_transform
#print axioms zero_R

def fields (B D : ℕ → ℕ → ℝ) (v x β : ℝ) (i : ℕ) :=
  if i < 9 then R (B i) (D i) v x β else curve 19 v (B i)

def variation (B : ℕ → ℕ → ℝ) (L M : ℕ → ℝ) (u : ℝ) (i : ℕ) :=
  19*u*(|B i 1-B i 0|+38*u*L i) + if i < 9 then 6*u*M i else 0

theorem fifteen_zero {X Y : Panel} {A : ℝ} (ha : 0 ≤ A)
    (B D : ℕ → ℕ → ℝ) (L M : ℕ → ℝ) (j : ℕ) (hj : j < 15)
    (hx' : X.interval ⊆ globalX.interval) (hb' : Y.interval ⊆ globalBeta.interval)
    (disc : ParameterDiscs X Y (CertRows.coeff (fields B D) j 0) (2^14*A))
    {x β v : ℝ} (hx : x ∈ X.interval) (hb : β ∈ Y.interval)
    (hv : 0 ≤ v) (hu : v ≤ 1/2^30)
    (hl : ∀ i < 17, 0 ≤ L i)
    (hL : ∀ i < 17, ∀ k < 19, |B i (k+1)-B i k| ≤ L i)
    (hm : ∀ i < 9, 0 ≤ M i) (hd : ∀ i < 9, D i 0 = 0)
    (h : ∀ i < 9, ∀ k, 1 ≤ k → k ≤ 19 → 19*|D i k|/(k:ℝ) ≤ M i) :
    let C := CertRows.coeff (fields B D) j
    |C v x β - fit2 X Y (fun k l => C 0 (X.point k) (Y.point l)) x β| ≤
      CertRows.err (variation B L M (1/2^30)) j + envelope X Y A tableTolerance := by
  apply CertRows.zero_panel ha (fields B D) j hj hx' hb' disc hx hb
  intro i hi
  have hv' : UnitPt v := ⟨hv,hu.trans (by norm_num)⟩
  unfold fields variation
  by_cases ht : i < 9
  · simp only [if_pos ht]
    exact zero_R hv' hu (hx' hx) (hb' hb) (hm i ht) (hd i ht) (h i ht) (hl i hi) (hL i hi)
  · simp only [if_neg ht,add_zero]
    exact zero_polynomial hv' hu (hl i hi) (B i) (hL i hi)

#print axioms fifteen_zero
end CertZero

