import Unified.Local16.MassChange
import Unified.Local16.L04DyadicPrefixes09

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open SHEUnified.Group09L04

def prefixScale (i : ℕ) : ℝ≥0 := ((2:ℝ≥0)^i)⁻¹
def prefixTime (J i : ℕ) : ℝ≥0 := prefixScale i - prefixScale J

theorem prefixScale_pos (i : ℕ) : 0 < prefixScale i := by unfold prefixScale; positivity
theorem prefixTime_antitone (J : ℕ) : Antitone (prefixTime J) := by
  intro i j h
  unfold prefixTime prefixScale
  exact tsub_le_tsub_right (inv_le_inv₀ (by positivity) (by positivity) |>.mpr (pow_le_pow_right₀ (by norm_num) h)) _
theorem prefixTime_le_one (J i : ℕ) : prefixTime J i ≤ 1 := by
  have h := prefixTime_antitone J (Nat.zero_le i)
  exact h.trans (by unfold prefixTime prefixScale; simp)
theorem prefixTime_end (J : ℕ) : prefixTime J J = 0 := tsub_self _

variable {Ω : Type*}
def prefixPenalty (M : ℝ≥0 → Ω → ℝ) (J : ℕ) (a δ : ℝ) (w : Ω) : ℝ :=
  ↑((range (J+1)).sup (fun i => Real.toNNReal (-log (M (prefixTime J i) w / (prefixScale i : ℝ)^a) - δ*i)))

theorem prefixPenalty_nonneg (M : ℝ≥0 → Ω → ℝ) (J : ℕ) (a δ : ℝ) (w : Ω) :
    0 ≤ prefixPenalty M J a δ w := by unfold prefixPenalty; positivity

theorem prefixPenalty_ge {M : ℝ≥0 → Ω → ℝ} {J n : ℕ} {a δ : ℝ} {w : Ω} (hn : n ≤ J) :
    -log (M (prefixTime J n) w / (prefixScale n : ℝ)^a) - δ*n ≤ prefixPenalty M J a δ w := by
  calc
    _ ≤ (Real.toNNReal (-log (M (prefixTime J n) w / (prefixScale n : ℝ)^a) - δ*n) : ℝ) := Real.le_coe_toNNReal _
    _ ≤ _ := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => Real.toNNReal (-log (M (prefixTime J i) w / (prefixScale i : ℝ)^a) - δ*i)) (mem_range.mpr (by omega)))

theorem prefix_log_scale (i : ℕ) (a : ℝ) :
    log ((prefixScale i : ℝ)^a) = - (i:ℝ)*a*log 2 := by
  rw [Real.log_rpow (by exact_mod_cast prefixScale_pos i)]
  simp only [prefixScale,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_ofNat,Real.log_inv,Real.log_pow]
  ring

theorem prefix_log_bound {M : ℝ≥0 → Ω → ℝ} {J n : ℕ} {a δ B : ℝ} {w : Ω}
    (hn : n ≤ J) (hB : 0 < B) (h0 : 0 < M (prefixTime J 0) w)
    (hM : M (prefixTime J 0) w ≤ B) (hm : 0 < M (prefixTime J n) w) :
    log (M (prefixTime J 0) w) - log (M (prefixTime J n) w)
      ≤ |log B| + (|a| *log 2+|δ| )*n + prefixPenalty M J a δ w := by
  have h := prefixPenalty_ge (M := M) (a := a) (δ := δ) (w := w) hn
  rw [Real.log_div hm.ne' ((Real.rpow_pos_of_pos (by exact_mod_cast prefixScale_pos n) a).ne'),prefix_log_scale] at h
  have hx := Real.log_le_log h0 hM
  have habs : a*log 2 ≤ |a| *log 2 := mul_le_mul_of_nonneg_right (le_abs_self a) (Real.log_nonneg (by norm_num))
  have hh := mul_le_mul_of_nonneg_right (add_le_add habs (le_abs_self δ)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith [le_abs_self (log B)]

theorem prefix_telescoping (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, (f (i-1)-f i)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n),ih]
    simp
    try ring

def prefixResidual (L A : ℝ≥0 → Ω → ℝ) (c₁ : ℝ) (J i : ℕ) (w : Ω) :=
  max (-(L (prefixTime J (i-1)) w - L (prefixTime J i) w) -
    (c₁/2)*(A (prefixTime J (i-1)) w - A (prefixTime J i) w)) 0

theorem prefix_clock_path {M L A : ℝ≥0 → Ω → ℝ} {J n : ℕ}
    {a δ B c₁ R : ℝ} {w : Ω}
    (hn : n ≤ J) (hB : 0 < B) (hc : 0 < c₁) (hM : M (prefixTime J 0) w ≤ B)
    (pos : ∀ i ≤ J, 0 < M (prefixTime J i) w)
    (eq : ∀ i ≤ J, log (M (prefixTime J i) w) = L (prefixTime J i) w+c₁*A (prefixTime J i) w+R) :
    (c₁/2)*(∑ i ∈ Ioc 0 n, (A (prefixTime J (i-1)) w - A (prefixTime J i) w)) ≤
      |log B| + (|a| *log 2+|δ| )*n + prefixPenalty M J a δ w +
      partialSum (prefixResidual L A c₁ J) n w := by
  have hs : ∀ i ∈ Ioc 0 n,
      (c₁/2)*(A (prefixTime J (i-1)) w - A (prefixTime J i) w) ≤
      log (M (prefixTime J (i-1)) w)-log (M (prefixTime J i) w)+prefixResidual L A c₁ J i w := by
    intro i hi
    have inJ := (Finset.mem_Ioc.mp hi).2.trans hn
    rw [eq i inJ,eq (i-1) (Nat.sub_le .. |>.trans inJ)]
    unfold prefixResidual
    have h := le_max_left (-(L (prefixTime J (i-1)) w - L (prefixTime J i) w) -
      (c₁/2)*(A (prefixTime J (i-1)) w - A (prefixTime J i) w)) 0
    linarith
  have h := Finset.sum_le_sum hs
  rw [← Finset.mul_sum,Finset.sum_add_distrib,prefix_telescoping (fun i => log (M (prefixTime J i) w)) n] at h
  exact h.trans (add_le_add_left (prefix_log_bound (a := a) (δ := δ) hn hB (pos 0 (Nat.zero_le J)) hM (pos n hn)) _)

end Unified.Local16
#print axioms Unified.Local16.prefix_clock_path
