import Actual.Interpolate
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {S : ℝ → Ω → ℝ}
    {K n : ℕ} {j : ℤ} {x z r q L H : ℝ}

def modulus (P : Measure Ω) (S : ℝ → Ω → ℝ) (q H L : ℝ) :=
  ∀ x z, eLpNorm (fun ω => S x ω - S z ω) (ENNReal.ofReal q) P ≤
    ENNReal.ofReal (L * |x-z|^H)

theorem one_edge (h : modulus P S q H L) (hq : 0 < q) (hL : 0 ≤ L)
    (hr : 0 < r) (n : ℕ) (j : ℤ) :
    P {ω | r^n < dist (S (sampleAt n j) ω) (S (sampleAt n (j+1)) ω)} ≤
      ENNReal.ofReal (L^q * (((1/2:ℝ) ^ H / r)^q)^n) := by
  let x := sampleAt n j
  let z := sampleAt n (j+1)
  let f := fun ω => S x ω - S z ω
  have hz : |x-z| = (1/2:ℝ)^n := by
    rw [show z = x + (1/2:ℝ)^n from sample_next n j]
    simp
  have hn := h x z
  rw [hz] at hn
  have hu : 0 < r^n := by positivity
  have he := meas_ge_le_mul_pow_eLpNorm_eNorm P (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top (f:=f) (ENNReal.ofReal_pos.mpr hu).ne'
      (fun hu => (ENNReal.ofReal_ne_top hu).elim)
  rw [ENNReal.toReal_ofReal hq.le] at he
  refine le_trans (measure_mono ?_) (he.trans ?_)
  · intro ω hω
    change ENNReal.ofReal (r^n) ≤ ‖f ω‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa [f,x,z,Real.dist_eq] using le_of_lt hω)
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hn hq.le) _).trans_eq ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le,mul_comm,← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos hu,ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    mul_div_assoc,Real.mul_rpow hL (by positivity)]
  congr 2
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),← div_pow,
    ← Real.rpow_natCast_mul (by positivity),mul_comm (n:ℝ),Real.rpow_mul_natCast (by positivity)]

theorem many_edges (h : modulus P S q H L) (hq : 0 < q) (hL : 0 ≤ L)
    (hr : 0 < r) (K n : ℕ) :
    P {ω | ¬ uniformStep K n r (fun x => S x ω)} ≤
      ENNReal.ofReal (2*K*L^q * (2 * ((1/2:ℝ) ^ H / r)^q)^n) := by
  let A := fun j => {ω | r^n < dist (S (sampleAt n j) ω) (S (sampleAt n (j+1)) ω)}
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le (μ:=P) (indices K n) A).trans
    ((Finset.sum_le_sum fun j _ => one_edge h hq hL hr n j).trans_eq ?_))
  · intro ω hw
    simp only [mem_ofPred_eq,uniformStep,not_forall,not_le] at hw
    obtain ⟨i,hi,hz⟩ := hw
    exact mem_biUnion hi hz
  have he : (indices K n).card = 2*K*2^n := by
    rw [indices,Int.card_Ico,show (K:ℤ)*2^n - -(K*2^n) = ↑(2*K*2^n:ℕ) by push_cast; ring]
    rw [Int.toNat_natCast]
  rw [Finset.sum_const,nsmul_eq_mul,he,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [mul_pow]
  congr 1
  ring

end SHEClosed.Actual.Regularity
