import MSGOriginal
import MSGUpper
import Unified.Hit27.HitLaplace27
import Unified.ManyLog.Upper

/-! A rate is selected on an existing sequence, with all tests at one
fixed depth charged together. No thinning or independent choice of paths. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Gain37
open ManyLog G23.Sampling
universe u
variable {α γ : ℝ} {w : Windows} {d : Data α γ}
    {e : Errors.{u} α γ w} {p : ℕ → Pair.{u} α γ}

def Fees (p : ℕ → Pair.{u} α γ) (R : ℕ → ℝ → Prop) : Prop :=
  ∃ fee : ℕ → ℝ, (∀ n, 0 ≤ fee n) ∧
    Tendsto (fun n => fee n / (p n).m) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, R n (fee n)

theorem capture {R : ℕ → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, R n (ε*(p n).m)) : Fees p R := by
  classical
  let S (n : ℕ) := (Finset.range (n+1)).filter (fun j => R n (rate j*(p n).m))
  let a (n : ℕ) := if hs : (S n).Nonempty then (S n).max' hs else 0
  have hp (j : ℕ) : 0 < rate j := by unfold rate; positivity
  have mem (j : ℕ) : ∀ᶠ n in atTop, j ∈ S n := by
    filter_upwards [eventually_ge_atTop j,h (rate j) (hp j)] with n hn hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hr⟩
  have top : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [mem j] with n hn
    have hs : (S n).Nonempty := ⟨j,hn⟩
    simp only [a,dite_eq_left hs]
    exact Finset.le_max' _ _ hn
  refine ⟨fun n => rate (a n)*(p n).m,fun n => (mul_pos (hp _) (p n).m_pos).le,?_,?_⟩
  · have t : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine (t.comp top).congr' (Eventually.of_forall fun n => ?_)
    exact (mul_div_cancel_right₀ _ (p n).m_pos.ne').symm
  filter_upwards [mem 0] with n hn
  have hs : (S n).Nonempty := ⟨0,hn⟩
  have ma : a n ∈ S n := by
    simp only [a,dite_eq_left hs]
    exact Finset.max'_mem _ hs
  exact (Finset.mem_filter.mp ma).2

def Screen (w : Windows) (p : Pair.{u} α γ) (N : ℕ) (z : ℝ) :=
  ∀ i : ℕ, 3 ≤ i → i ≤ N → ∀ y : ℝ, |y| ≤ 1 →
    ∀ o : Ordinary.{u} α γ, o.realizes p.coef.ξ p.coef.A →
    LaplaceBound o w (ManyLog.h i) (Real.sqrt (ManyLog.h N))
      ((ManyLog.h N)^exponentA α γ) y z

def BothTimes (d : Data α γ) (w : Windows) (p : Pair.{u} α γ) (i : ℕ) (z : ℝ) :=
  ∀ y : ℝ, |y| ≤ 2 → ∀ o : Ordinary.{u} α γ, o.realizes p.coef.ξ p.coef.A →
    (∀ l : ℕ, 1 ≤ l → l ≤ w.J d i →
      LaplaceBound o w ((l:ℝ)*w.Δ d i) (w.R*w.r i/4) (w.η d i) y z) ∧
    (∀ l < w.J d i, LaplaceBound o w (2*tau (w.u i)-(l:ℝ)*w.Δ d i)
      (3*w.R*w.r i/4) (w.η d i^2) y z)

theorem screen_fee {N : ℕ} (hm : Small p (e.terminals N)) :
    Fees p (fun n => Screen w (p n) N) :=
  capture fun _ he => hm.terminals he

theorem both_fee {i : ℕ} (hm : Small p (e.upper d i)) :
    Fees p (fun n => BothTimes d w (p n) i) :=
  capture fun _ he => hm.upper he

end Unified.Gain37
