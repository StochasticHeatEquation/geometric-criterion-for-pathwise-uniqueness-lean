import Unified.Theory01.PowerOrder

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

/-- Iteration uses the uncut power at every stage. The formula makes
sense off the local strip too, with no assertions there. -/
def iterate (α c : ℝ) : ℕ → Family
  | 0 => fun _ => 0
  | n+1 => fun μ => step μ α c (iterate α c n μ)

def localFlow (α c : ℝ) : Family :=
  fun μ t x => limsup (fun n => iterate α c n μ t x) atTop

theorem iter_joint (α c : ℝ) (n : ℕ) : Joint (iterate α c n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact joint_step ih α c

theorem local_joint (α c : ℝ) : Joint (localFlow α c) :=
  Measurable.limsup (f:=fun n (p : Start × ℝ × ℝ) => iterate α c n p.1 p.2.1 p.2.2)
    (fun n => iter_joint α c n)

theorem Setup.iter_cone (s : Setup α c h R μ) (n : ℕ) : Cone μ h (iterate α c n μ) := by
  induction n with
  | zero => exact zero_cone μ h
  | succ n ih => exact s.preserve ih

theorem Setup.iter_gap (s : Setup α c h R μ) (n : ℕ) :
    ∀ t ∈ Ioc 0 h, ∀ x,
      |iterate α c n μ t x - iterate α c (n+1) μ t x| ≤ heat μ t x * (1/2)^n := by
  induction n with
  | zero =>
    intro t ht x
    change |(0:ℝ) - iterate α c 1 μ t x| ≤ _
    have e := (s.iter_cone 1).range t ht x
    rw [zero_sub, abs_neg, abs_of_nonneg e.1, pow_zero,mul_one]
    exact e.2
  | succ n ih =>
    intro t ht x
    rw [pow_succ]
    exact s.relative_step (s.iter_cone n) (s.iter_cone (n+1)) (by positivity) ih ht x

theorem Setup.iter_dist (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) (x : ℝ) :
    ∀ n : ℕ, dist (iterate α c n μ t x) (iterate α c (n+1) μ t x) ≤
      heat μ t x * (1/2)^n := by
  intro n
  simp only [Real.dist_eq]
  exact s.iter_gap n t ht x

theorem Setup.converges (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) (x : ℝ) :
    Tendsto (fun n => iterate α c n μ t x) atTop (𝓝 (localFlow α c μ t x)) := by
  have hc : CauchySeq (fun n => iterate α c n μ t x) :=
    cauchySeq_of_le_geometric (1/2) (heat μ t x) (by norm_num : (1:ℝ)/2 < 1) (s.iter_dist ht x)
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
  unfold localFlow
  rw [hl.limsup_eq]
  exact hl

theorem Setup.limit_cone (s : Setup α c h R μ) : Cone μ h (localFlow α c μ) :=
  ⟨(local_joint α c).sectionMeas μ, fun t ht x =>
    isClosed_Icc.mem_of_tendsto (s.converges ht x)
      (Eventually.of_forall fun n => (s.iter_cone n).range t ht x)⟩

theorem Setup.error (s : Setup α c h R μ) (n : ℕ) :
    ∀ t ∈ Ioc 0 h, ∀ x, |iterate α c n μ t x - localFlow α c μ t x| ≤
      heat μ t x * ((1/2)^n / (1-1/2)) := by
  intro t ht x
  rw [← Real.dist_eq, ← mul_div_assoc]
  exact dist_le_of_le_geometric_of_tendsto (1/2) (heat μ t x) (by norm_num : (1:ℝ)/2 < 1)
    (s.iter_dist ht x) (s.converges ht x) n

theorem decay (a : ℝ) : Tendsto (fun n : ℕ => a * (1/2)^n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul a

theorem Setup.fixed (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) (x : ℝ) :
    localFlow α c μ t x = step μ α c (localFlow α c μ) t x := by
  have hs : Tendsto (fun n => iterate α c (n+1) μ t x) atTop (𝓝 (localFlow α c μ t x)) :=
    (s.converges ht x).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hs
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (decay (heat μ t x))
    (fun _ => dist_nonneg) ?_
  intro n
  simp only [Real.dist_eq]
  have e := s.relative_step (s.iter_cone n) s.limit_cone
    (by positivity : 0 ≤ (1/2:ℝ)^n / (1-1/2)) (s.error n) ht x
  rw [show (1/2:ℝ)^n / (1-1/2) * (1/2) = (1/2:ℝ)^n by ring] at e
  exact e

theorem Setup.unique (s : Setup α c h R μ) (p : Cone μ h v)
    (e : ∀ t ∈ Ioc 0 h, ∀ x, v t x = step μ α c v t x) (ht : t ∈ Ioc 0 h) (x : ℝ) :
    v t x = localFlow α c μ t x := by
  have b (n : ℕ) : ∀ t ∈ Ioc 0 h, ∀ x,
      |iterate α c n μ t x - v t x| ≤ heat μ t x * (1/2)^n := by
    induction n with
    | zero =>
      intro t q y
      change |(0:ℝ) - v t y| ≤ _
      rw [zero_sub, abs_neg, abs_of_nonneg (p.range t q y).1, pow_zero,mul_one]
      exact (p.range t q y).2
    | succ n ih =>
      intro t q y
      have a := s.relative_step (s.iter_cone n) p (by positivity) ih q y
      rw [← e t q y] at a
      rw [pow_succ]
      exact a
  refine tendsto_nhds_unique ?_ (s.converges ht x)
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (decay (heat μ t x))
    (fun _ => dist_nonneg) ?_
  intro n
  simp only [Real.dist_eq]
  exact b n t ht x

end Unified.Theory01.PowerHeat
