import Mathlib
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Indices start at 1. Clipping the partial sum at J is extension by zero.
The two results do not use adaptedness, a filtration, or centering. -/
noncomputable section
open MeasureTheory Filter Topology Finset
namespace SHEUnified.Group09L04
universe v
variable {Ω : Type v}

def partialSum (z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Ioc 0 n, z i ω

def clipped (z : ℕ → Ω → ℝ) (J n : ℕ) := partialSum z (min n J)

def blockSq (f : ℕ → Ω → ℝ) (s n : ℕ) (ω : Ω) : ℝ :=
  (f (s+n) ω - f s ω)^2

def tree (f : ℕ → Ω → ℝ) : ℕ → ℕ → Ω → ℝ
  | 0, s => blockSq f s 1
  | l+1, s => fun ω => blockSq f s (2^(l+1)) ω +
      (tree f l s ω + tree f l (s+2^l) ω)

def peak (f : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun ω => max (peak f n ω) (blockSq f 0 (n+1) ω)

theorem tree_nn (f : ℕ → Ω → ℝ) (l s : ℕ) (ω : Ω) :
    0 ≤ tree f l s ω := by
  induction l generalizing s with
  | zero => exact sq_nonneg _
  | succ l ih =>
    rw [tree]
    exact add_nonneg (sq_nonneg _) (add_nonneg (ih s) (ih _))

theorem root_le (f : ℕ → Ω → ℝ) (l s : ℕ) (ω : Ω) :
    blockSq f s (2^l) ω ≤ tree f l s ω := by
  cases l with
  | zero => simp [tree]
  | succ l =>
    rw [tree]
    exact le_add_of_nonneg_right (add_nonneg (tree_nn ..) (tree_nn ..))

theorem combine_sq {a b k E : ℝ} (hk : 0 < k) (hb : b^2 ≤ k * E) :
    (a+b)^2 ≤ (k+1) * (a^2+E) := by
  apply le_of_mul_le_mul_left _ hk
  nlinarith only [sq_nonneg (k*a-b),mul_nonneg (add_pos hk one_pos).le (sub_nonneg.mpr hb)]

theorem block_tree (f : ℕ → Ω → ℝ) (l s n : ℕ) (hn : n ≤ 2^l) (ω : Ω) :
    blockSq f s n ω ≤ ((l:ℝ)+1) * tree f l s ω := by
  induction l generalizing s n with
  | zero =>
    rw [pow_zero] at hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      simpa [blockSq] using tree_nn f 0 s ω
    have e : n = 1 := by omega
    simp [tree,e]
  | succ l ih =>
    rw [tree,Nat.cast_succ]
    have kl : 0 < (l:ℝ)+1 := by positivity
    have kp := add_pos kl one_pos
    let m : ℕ := 2^l
    have root : 0 ≤ blockSq f s (2^(l+1)) ω := sq_nonneg _
    by_cases h : n ≤ m
    · refine (ih s n h).trans (mul_le_mul
        (le_add_of_nonneg_right zero_le_one) ?_ (tree_nn ..) kp.le)
      exact (le_add_of_nonneg_right (tree_nn f l (s+2^l) ω)).trans
        (le_add_of_nonneg_left root)
    · have he : n - m ≤ m := by
        rw [pow_succ] at hn
        unfold m
        omega
      have step := combine_sq (a := f (s+m) ω - f s ω) (b := f (s+m+(n-m)) ω - f (s+m) ω)
        kl (ih (s+m) (n-m) he)
      rw [show s+m+(n-m) = s+n by omega,
        show f (s+m) ω - f s ω + (f (s+n) ω - f (s+m) ω) = f (s+n) ω - f s ω by ring] at step
      exact step.trans (mul_le_mul_of_nonneg_left
        ((add_le_add (root_le f l s ω) le_rfl).trans (le_add_of_nonneg_left root)) kp.le)

theorem peak_le (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ n, 1 ≤ n → n ≤ N → blockSq f 0 n ω ≤ d) : peak f N ω ≤ d := by
  induction N with
  | zero => exact hd
  | succ N ih =>
    rw [peak]
    exact max_le (ih fun n hn hN => h n hn (by omega)) (h _ (by omega) le_rfl)

theorem block_le_peak (f : ℕ → Ω → ℝ) {n N : ℕ} (hn : n ≤ N) (ω : Ω) :
    blockSq f 0 n ω ≤ peak f N ω := by
  induction N with
  | zero =>
    have e : n = 0 := by omega
    simp [peak,blockSq,e]
  | succ N ih =>
    rw [peak]
    by_cases h : n ≤ N
    · exact (ih h).trans (le_max_left _ _)
    · rw [show n = N+1 by omega]
      exact le_max_right _ _

theorem peak_nn (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : 0 ≤ peak f N ω :=
  (show 0 ≤ blockSq f 0 0 ω from sq_nonneg _).trans (block_le_peak f (Nat.zero_le N) ω)

variable [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → Ω → ℝ} {C : ℝ} {J : ℕ}

/-- The interval hypothesis on the original variables. Integrability is
explicit since Lean's Bochner integral defaults to zero off its domain. -/
def IntervalL2 (P : Measure Ω) (z : ℕ → Ω → ℝ) (J : ℕ) (C : ℝ) : Prop :=
  ∀ s t : ℕ, s < t → t ≤ J →
    Integrable (fun ω => (∑ i ∈ Ioc s t, z i ω)^2) P ∧
      (∫ ω, (∑ i ∈ Ioc s t, z i ω)^2 ∂P) ≤ C * ((t:ℝ)-s)

theorem clipped_block (hc : 0 ≤ C) (h : IntervalL2 P z J C) (s n : ℕ) :
    Integrable (blockSq (clipped z J) s n) P ∧
      (∫ ω, blockSq (clipped z J) s n ω ∂P) ≤ C * (n:ℝ) := by
  let a := min s J
  let b := min (s+n) J
  have hab : a ≤ b := min_le_min (Nat.le_add_right _ _) le_rfl
  have eq : blockSq (clipped z J) s n = fun ω => (∑ i ∈ Ioc a b, z i ω)^2 := by
    funext ω
    change ((∑ i ∈ Ioc 0 b, z i ω) - ∑ i ∈ Ioc 0 a, z i ω)^2 = _
    rw [← sum_Ioc_consecutive (fun i => z i ω) (Nat.zero_le a) hab,add_sub_cancel_left]
  rw [eq]
  rcases hab.eq_or_lt with he | hl
  · rw [he]
    simp [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨hi,hm⟩ := h a b hl (min_le_right _ _)
  have size : b ≤ n+a := by unfold a b; omega
  have bound : (b:ℝ) ≤ (n:ℝ)+a := by exact_mod_cast size
  exact ⟨hi,hm.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr bound) hc)⟩

theorem tree_mean (hc : 0 ≤ C) (h : IntervalL2 P z J C) (l s : ℕ) :
    Integrable (tree (clipped z J) l s) P ∧
      (∫ ω, tree (clipped z J) l s ω ∂P) ≤ C * ((l:ℝ)+1) * (2:ℝ)^l := by
  induction l generalizing s with
  | zero => simpa [tree] using clipped_block hc h s 1
  | succ l ih =>
    obtain ⟨i₀,h₀⟩ := clipped_block hc h s (2^(l+1))
    obtain ⟨i₁,h₁⟩ := ih s
    obtain ⟨i₂,h₂⟩ := ih (s+2^l)
    rw [tree]
    refine ⟨i₀.add (i₁.add i₂),?_⟩
    have ib : Integrable (fun ω => tree (clipped z J) l s ω +
        tree (clipped z J) l (s+2^l) ω) P := i₁.add i₂
    rw [integral_add i₀ ib,integral_add i₁ i₂]
    refine (add_le_add h₀ (add_le_add h₁ h₂)).trans_eq ?_
    push_cast
    rw [pow_succ]
    ring

theorem peak_int (hc : 0 ≤ C) (h : IntervalL2 P z J C) (N : ℕ) :
    Integrable (peak (clipped z J) N) P := by
  induction N with
  | zero => exact integrable_zero _ _ _
  | succ N ih =>
    rw [peak]
    exact ih.sup (clipped_block hc h 0 (N+1)).1

theorem dyadic_prefix_maximal (hc : 0 ≤ C) (h : IntervalL2 P z J C) (l : ℕ) :
    (∫ ω, peak (clipped z J) (2^l) ω ∂P) ≤ C * ((l:ℝ)+1)^2 * (2:ℝ)^l := by
  obtain ⟨hi,he⟩ := tree_mean hc h l 0
  have hp : 0 ≤ (l:ℝ)+1 := by positivity
  have pt (ω : Ω) : peak (clipped z J) (2^l) ω ≤
      ((l:ℝ)+1) * tree (clipped z J) l 0 ω :=
    peak_le _ _ ω (mul_nonneg hp (tree_nn ..)) (fun n _ hn => block_tree _ l 0 n hn ω)
  refine (integral_mono (peak_int hc h _) (hi.const_mul _) pt).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by ring)

/-- A single nonnegative random variable charges all levels through J.
Its expectation has a bound independent of J. -/
def charge (z : ℕ → Ω → ℝ) (J : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ range (J+1), (4/9:ℝ)^l * peak (clipped z J) (2^l) ω

def rate (l : ℕ) : ℝ := ((l:ℝ)+1)^2 * (8/9:ℝ)^l

theorem rate_sum : Summable rate := by
  have h : ‖(8/9:ℝ)‖ < 1 := by norm_num
  have u := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have v := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left (2:ℝ)
  have w := summable_pow_mul_geometric_of_norm_lt_one 0 h
  refine ((u.add v).add w).congr fun l => ?_
  simp only [rate,pow_one,pow_zero]
  ring

theorem charge_mean (hc : 0 ≤ C) (h : IntervalL2 P z J C) :
    Integrable (charge z J) P ∧
    (∫ ω, charge z J ω ∂P) ≤ C * ∑' l, rate l := by
  let a := fun l : ℕ => fun ω => (4/9:ℝ)^l * peak (clipped z J) (2^l) ω
  have ha (l) (_ : l ∈ range (J+1)) : Integrable (a l) P :=
    (peak_int hc h _).const_mul _
  refine ⟨integrable_finsetSum _ ha,?_⟩
  change (∫ ω, ∑ l ∈ range (J+1), a l ω ∂P) ≤ _
  rw [integral_finsetSum _ ha]
  refine le_trans (b := C * ∑ l ∈ range (J+1), rate l) ?_
    (mul_le_mul_of_nonneg_left (rate_sum.sum_le_tsum _ (fun l _ => by unfold rate; positivity)) hc)
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  unfold a rate
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (dyadic_prefix_maximal hc h l)
    (by positivity : 0 ≤ (4/9:ℝ)^l)).trans_eq ?_
  rw [show (8/9:ℝ) = 4/9 * 2 by norm_num,mul_pow]
  ring

omit [MeasurableSpace Ω] in
theorem charge_prefix {R : ℝ} (hr : 0 ≤ R) {ω : Ω} (h : charge z J ω ≤ R)
    {n : ℕ} (_hn : 1 ≤ n) (hnJ : n ≤ J) :
    |partialSum z n ω| ≤ Real.sqrt R * (3/2:ℝ)^(Nat.clog 2 n) := by
  let l := Nat.clog 2 n
  have hl : l ≤ J := Nat.clog_le_of_le_pow (hnJ.trans Nat.lt_two_pow_self.le)
  have le : (4/9:ℝ)^l * peak (clipped z J) (2^l) ω ≤ R :=
    (single_le_sum (f := fun j => (4/9:ℝ)^j * peak (clipped z J) (2^j) ω)
      (fun j _ => mul_nonneg (by positivity) (peak_nn ..))
      (mem_range.mpr (Nat.lt_succ_of_le hl))).trans h
  have hb := block_le_peak (clipped z J) (Nat.le_pow_clog (by decide : 1 < 2) n) ω
  have eq : blockSq (clipped z J) 0 n ω = (partialSum z n ω)^2 := by
    simp [blockSq,clipped,min_eq_left hnJ,partialSum]
  rw [eq] at hb
  have hsq : (partialSum z n ω)^2 ≤ (Real.sqrt R * (3/2:ℝ)^l)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (4/9:ℝ)^l)
    refine ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (4/9:ℝ)^l)).trans le).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hr,mul_left_comm,← pow_mul, Nat.mul_comm l 2,
      pow_mul,← mul_pow,show (4/9:ℝ)*(3/2)^2 = 1 by norm_num,one_pow,mul_one]
  have hq := sq_le_sq.mp hsq
  rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt R * (3/2:ℝ)^l)] at hq
  exact hq

theorem absorb_geometric {R δ : ℝ} (hR : 0 ≤ R) (hd : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      R * (3/2:ℝ)^(Nat.clog 2 n) ≤ δ * n + B := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) < 1)).const_mul R
  rw [mul_zero] at hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (half_pos hd)))
  refine ⟨R * (3/2:ℝ)^N,by positivity,?_⟩
  intro n hn
  let l := Nat.clog 2 n
  rcases le_total l N with h | h
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) h) hR).trans
      (le_add_of_nonneg_left (by positivity))
  have hn' : (2:ℕ)^l ≤ 2*n := by
    by_cases hz : l = 0
    · rw [hz,pow_zero]
      omega
    have pred : 2^(l-1) < n := Nat.pow_lt_of_lt_clog (b := 2) (x := n)
      (show l-1 < l by omega)
    rw [show l=l-1+1 by omega,pow_succ]
    omega
  have bound : (2:ℝ)^l ≤ 2*n := by exact_mod_cast hn'
  have he : R * (3/4:ℝ)^l ≤ δ/2 := (hN l h).le
  calc
    _ = (R * (3/4:ℝ)^l) * 2^l := by
      rw [mul_assoc,← mul_pow,show (3/4:ℝ)*2=3/2 by norm_num]
    _ ≤ δ/2 * (2*n) := mul_le_mul he bound (by positivity) (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ R * (3/2:ℝ)^N by positivity]

/-- The constants precede the horizon, sample space and family. -/
theorem reverse_prefix_bad {C δ ε : ℝ} (hc : 0 ≤ C) (hd : 0 < δ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {Ω : Type v} [_m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {J : ℕ} {z : ℕ → Ω → ℝ}, IntervalL2 P z J C →
      P.real {ω | ∀ n : ℕ, 1 ≤ n → n ≤ J → |partialSum z n ω| ≤ δ*n + B}ᶜ ≤ ε := by
  let S := ∑' l, rate l
  have hS : 0 ≤ S := tsum_nonneg fun l => by unfold rate; positivity
  let R := (C*S+1)/ε
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨B,hB,h⟩ := absorb_geometric (Real.sqrt_nonneg R) hd
  refine ⟨B,hB,?_⟩
  intro Ω m P pr J z hZ
  obtain ⟨hi,hmean⟩ := charge_mean hc hZ
  let A : Set Ω := {ω | R ≤ charge z J ω}
  have nn : 0 ≤ᵐ[P] charge z J := by
    refine ae_of_all _ fun ω => ?_
    change 0 ≤ ∑ l ∈ range (J+1), (4/9:ℝ)^l * peak (clipped z J) (2^l) ω
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (peak_nn ..)
  have small : P.real A ≤ ε := by
    apply le_of_mul_le_mul_left _ hr
    refine ((mul_meas_ge_le_integral_of_nonneg nn hi R).trans hmean).trans ?_
    unfold R
    rw [div_mul_cancel₀ _ he.ne']
    exact le_add_of_nonneg_right zero_le_one
  refine le_trans (b := P.real A) (measureReal_mono ?_) small
  intro ω hω
  by_contra outside
  apply hω
  intro n hn hnJ
  exact (charge_prefix hr.le (le_of_not_ge outside) hn hnJ).trans (h n hn)

/-- Outer probabilities suffice, so no measurability assumption is added. -/
theorem lower_prob_of_bad {A : Set Ω} [IsProbabilityMeasure P] {ε : ℝ}
    (h : P.real Aᶜ ≤ ε) : 1-ε ≤ P.real A := by
  have hu := measureReal_union_le (μ := P) A Aᶜ
  rw [Set.union_compl_self,probReal_univ] at hu
  linarith only [hu,h]

theorem reverse_prefix {C δ ε : ℝ} (hc : 0 ≤ C) (hd : 0 < δ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {Ω : Type v} [_m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {J : ℕ} {z : ℕ → Ω → ℝ}, IntervalL2 P z J C →
      1-ε ≤ P.real {ω | ∀ n : ℕ, 1 ≤ n → n ≤ J → |partialSum z n ω| ≤ δ*n + B} := by
  obtain ⟨B,hB,h⟩ := reverse_prefix_bad.{v} hc hd he
  refine ⟨B,hB,?_⟩
  intro Ω m P pr J z hZ
  exact lower_prob_of_bad (h hZ)

end SHEUnified.Group09L04

#check SHEUnified.Group09L04.dyadic_prefix_maximal
#print axioms SHEUnified.Group09L04.dyadic_prefix_maximal
#check SHEUnified.Group09L04.peak_le
#print axioms SHEUnified.Group09L04.peak_le
#check SHEUnified.Group09L04.block_le_peak
#print axioms SHEUnified.Group09L04.block_le_peak
#check SHEUnified.Group09L04.reverse_prefix_bad
#print axioms SHEUnified.Group09L04.reverse_prefix_bad
#check SHEUnified.Group09L04.lower_prob_of_bad
#print axioms SHEUnified.Group09L04.lower_prob_of_bad
#check SHEUnified.Group09L04.reverse_prefix
#print axioms SHEUnified.Group09L04.reverse_prefix
