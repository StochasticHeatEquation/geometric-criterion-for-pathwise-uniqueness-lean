import Unified.Local17.LateMiss
import Unified.Local17.Cover11Weights
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Physical

/-- After summing the cells, the even and odd subsequences are geometric.
The initial odd term accounts for the lost half-level. -/
def lateRate (t : ℝ) (n : ℕ) := t⁻¹ ^ n * (t ^ 3) ^ (n/2)

theorem lateRate_even {t : ℝ} (ht : 0 < t) (n : ℕ) :
    lateRate t (2*n) = t ^ n := by
  rw [lateRate,show 2*n/2 = n by omega,pow_mul,← mul_pow]
  congr 1
  field_simp

theorem lateRate_odd {t : ℝ} (ht : 0 < t) (n : ℕ) :
    lateRate t (2*n+1) = t⁻¹ * t ^ n := by
  rw [← lateRate_even ht,lateRate,lateRate,show (2*n+1)/2 = 2*n/2 by omega,pow_succ']
  ring

theorem lateRate_sum {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Summable (lateRate t) := by
  have hs := summable_geometric_of_lt_one ht.1.le ht.2
  apply Summable.even_add_odd
  · simp only [lateRate_even ht.1]
    exact hs
  · simp only [lateRate_odd ht.1]
    exact hs.mul_left t⁻¹

variable {Ω : Type*} [m : MeasurableSpace Ω] {p : Measure Ω} {F : Filtration ℕ m}
    {K : Law} {k b M C D r : ℝ}

def lateBad (b M : ℝ) (S : Ω → Set ℝ) (X : ℝ → ℕ → Ω → FM) (n : ℕ) : Set Ω :=
  ⋃ j, lateMiss (X (Cover11.center b n j)) M (n-n/2) (n/2) ∩
    Cover11.hit S (Cover11.window b n j)

theorem lateRate_bound (hb : b ∈ Ioo (0:ℝ) 1)
    {L : ℝ} (hl : 0 ≤ L) (hr : r ∈ Icc (Real.sqrt b) 1) (n : ℕ) :
    (Cover11.number b n : ℝ) * (L * (b ^ (3/2:ℝ)) ^ (n/2) * r ^ (n-n/2)) ≤
      4 * L * lateRate (Real.sqrt b) n := by
  have h := Cover11.num hb n
  rw [← Real.sqrt_eq_rpow] at h
  have ht := Real.sqrt_pos.mpr hb.1
  have hq : b ^ (3/2:ℝ) = Real.sqrt b ^ 3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hb.1.le]
    norm_num
  rw [hq]
  have hr' := pow_le_one₀ (ht.le.trans hr.1) hr.2 (n:=n-n/2)
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hr')
    (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  unfold lateRate
  ring

theorem late_bc (hb : b ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    {L : ℝ} (hl : 0 ≤ L) {A : ∀ n, Fin (Cover11.number b n) → Set Ω}
    (ha : ∀ n j, p (A n j) ≤
      ENNReal.ofReal (L * (b ^ (3/2:ℝ)) ^ (n/2) * r ^ (n-n/2))) :
    ∀ᵐ ω ∂p, ∀ᶠ n in atTop, ω ∉ ⋃ j, A n j := by
  have ht : Real.sqrt b ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hb.1,(Real.sqrt_lt hb.1.le zero_le_one).mpr (by simpa using hb.2)⟩
  apply ae_eventually_notMem
  have hu (n : ℕ) : p (⋃ j, A n j) ≤ ENNReal.ofReal (4 * L * lateRate (Real.sqrt b) n) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun j _ => ha n j)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (lateRate_bound hb hl hr n)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hu)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold lateRate; positivity)
    ((lateRate_sum ht).mul_left _)]
  exact ENNReal.ofReal_ne_top

end Unified.Local17.Physical

#check Unified.Local17.Physical.lateRate
#print axioms Unified.Local17.Physical.lateRate
#check Unified.Local17.Physical.lateRate_even
#print axioms Unified.Local17.Physical.lateRate_even
#check Unified.Local17.Physical.lateRate_odd
#print axioms Unified.Local17.Physical.lateRate_odd
#check Unified.Local17.Physical.lateRate_sum
#print axioms Unified.Local17.Physical.lateRate_sum
#check Unified.Local17.Physical.lateBad
#print axioms Unified.Local17.Physical.lateBad
#check Unified.Local17.Physical.lateRate_bound
#print axioms Unified.Local17.Physical.lateRate_bound
#check Unified.Local17.Physical.late_bc
#print axioms Unified.Local17.Physical.late_bc
