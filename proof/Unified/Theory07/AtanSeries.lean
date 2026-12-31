import Unified.Theory07.GridPower
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed

namespace Unified.Theory07.Grid
open Real Fixed Finset
open scoped Topology
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem half_angle {x : ℝ} (hx : 0 ≤ x) :
    arctan x = 2 * arctan (x/(1+√(1+x*x))) := by
  let z := √(1+x*x)
  have hz : 0 < z := by unfold z; positivity
  have he : z^2 = 1+x*x := sq_sqrt (by positivity)
  have hl : x < z := by nlinarith
  have hu : x/(1+z) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hd : -1 < x/(1+z) := by linarith [show 0 ≤ x/(1+z) by positivity]
  rw [two_mul_arctan hd hu]
  congr 1
  have h0 : 0 < 1-(x/(1+z))^2 := by nlinarith
  rw [eq_div_iff h0.ne']
  field_simp
  linear_combination x*he

theorem atan_error {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/8) :
    let v := x * Series.horner id (-(x*x)) 40 0
    0 ≤ arctan x - v ∧ arctan x - v ≤ 1/2^224 := by
  intro v
  let f (i : ℕ) := x^(2*i+1) / ((2*i+1:ℕ):ℝ)
  have ht : Filter.Tendsto (fun n => ∑ i ∈ range n, (-1)^i*f i) Filter.atTop (𝓝 (arctan x)) := by
    simp only [f,← mul_div_assoc]
    exact (hasSum_arctan (x := x) (by rw [norm_eq_abs,abs_of_nonneg hl]; linarith)).tendsto_sum_nat
  have ha : Antitone f := by
    intro i j hij
    unfold f
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
    exact pow_le_pow_of_le_one hl (by linarith) (by omega)
  have hv : v = ∑ i ∈ range (2*20), (-1)^i * f i := by
    unfold v
    rw [Series.exact_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Series.coeff,f,Nat.zero_add,← sq x,neg_eq_neg_one_mul (x^2),mul_pow,
      pow_add,pow_one,pow_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring
  rw [hv]
  have h₁ := ha.alternating_series_le_tendsto ht 20
  have h₂ := ha.tendsto_le_alternating_series ht 20
  rw [sum_range_succ,show (-1:ℝ)^(2*20:ℕ) = 1 by norm_num,one_mul] at h₂
  have hb : f (2*20) ≤ 1/2^224 := by
    refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hu _) (by positivity)) ?_
    norm_num
  exact ⟨sub_nonneg.mpr h₁,by linarith only [h₂,hb]⟩

def oddAtan (u : Interval) : ℕ → Interval
  | 0 => point 0
  | k+1 => add (mul (oddAtan u k) u) (divInt one (2*(39-(k:ℤ))+1))

theorem oddAtan_mem {u : Interval} {v : ℝ} (h : inside u v) (n j : ℕ) (hj : j+n=40) :
    inside (oddAtan u n) (Series.horner id v n j) := by
  induction n generalizing j with
  | zero => simpa [oddAtan,Series.horner] using point_mem 0
  | succ k ih =>
    rw [oddAtan,Series.horner,id_eq,id_eq,mul_comm v,Series.coeff]
    have hc := divInt_mem one_mem (show (0:ℤ) < 2*(39-(k:ℤ))+1 by omega)
    rw [show (39:ℤ)-k=j by omega] at hc ⊢
    push_cast at hc
    exact add_mem (mul_mem (ih (j+1) (by omega)) h) hc

def minorAtan (a : Interval) := add (mul a (oddAtan (neg (mul a a)) 40)) ⟨-1,1⟩

theorem minorAtan_mem {a : Interval} {x : ℝ} (h : inside a x)
    (hl : 0 ≤ a.lo) (hu : 8*a.hi ≤ S) : inside (minorAtan a) (arctan x) := by
  have hx : 0 ≤ x := (div_nonneg (by exact_mod_cast hl) scale_pos.le).trans (ends h).1
  have hy : x ≤ 1/8 := by
    refine (ends h).2.trans ?_
    rw [div_le_div_iff₀ scale_pos (by norm_num),one_mul,mul_comm]
    exact_mod_cast hu
  have he := atan_error hx hy
  have hh := mul_mem h (oddAtan_mem (neg_mem (mul_mem h h)) 40 0 rfl)
  have hr : inside ⟨-1,1⟩ (arctan x - x * Series.horner id (-(x*x)) 40 0) := by
    simp only [inside,Int.cast_neg,Int.cast_one]
    exact ⟨le_trans (by norm_num) he.1,he.2⟩
  unfold minorAtan
  simpa only [add_sub_cancel] using add_mem hh hr

#print axioms half_angle
#print axioms atan_error
#print axioms oddAtan_mem
#print axioms minorAtan_mem
end Unified.Theory07.Grid
