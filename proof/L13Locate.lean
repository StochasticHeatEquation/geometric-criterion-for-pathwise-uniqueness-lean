import L13Innovation

/- Unique active half-open cell, including repeated grid nodes, and
   convergence of its endpoints. Nothing is asserted at time zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Innovations
open OrderChain.Discrete (Mesh)
set_option maxHeartbeats 500000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {q : Mesh P} {r : ℝ}

lemma node (q : Mesh P) (n j : ℕ) : (atNode q n j:ℝ) = q.time n j :=
  Real.coe_toNNReal _ (q.grid.mem n j).1

lemma increasing (q : Mesh P) (n : ℕ) {j k : ℕ} (h : j ≤ k) (hk : k ≤ q.N n) :
    q.time n j ≤ q.time n k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (Nat.le_of_succ_le hk)).trans (q.mono n k hk)

def active (q : Mesh P) (n : ℕ) (r : ℝ) (j : ℕ) :=
  j < q.N n ∧ r ∈ Ioc (q.time n j) (q.time n (j+1))

lemma exists_active (p : Partition q) (n : ℕ) (hr : r ∈ Ioc 0 q.horizon) :
    ∃ j, active q n r j := by
  have h0 : q.time n 0 < r := by rw [← node,p.start]; exact hr.1
  have ht : r ≤ q.time n (q.N n) := by
    rw [← node,p.stop]
    exact hr.2.trans (Real.le_coe_toNNReal _)
  have go (k : ℕ) (hk : k ≤ q.N n) (h : r ≤ q.time n k) : ∃ j, active q n r j := by
    induction k with
    | zero => exact (not_lt_of_ge h h0).elim
    | succ k ih =>
      rcases le_or_gt r (q.time n k) with h'|h'
      · exact ih (Nat.le_of_succ_le hk) h'
      exact ⟨k,hk,h',h⟩
  exact go (q.N n) le_rfl ht

lemma active_unique {n j k : ℕ} (h : active q n r j) (h' : active q n r k) : j = k := by
  rcases lt_trichotomy j k with a|a|a
  · exact (not_lt_of_ge (h.2.2.trans (increasing q n a h'.1.le)) h'.2.1).elim
  · exact a
  exact (not_lt_of_ge (h'.2.2.trans (increasing q n a h.1.le)) h.2.1).elim

def index (q : Mesh P) (n : ℕ) (r : ℝ) : ℕ := by
  classical
  exact if h : ∃ j, active q n r j then h.choose else 0

lemma selected (p : Partition q) (n : ℕ) (hr : r ∈ Ioc 0 q.horizon) :
    active q n r (index q n r) := by
  classical
  rw [index,dite_eq_left (exists_active p n hr)]
  exact (exists_active p n hr).choose_spec

lemma node_close (p : Partition q) (hr : r ∈ Ioc 0 q.horizon) :
    Tendsto (fun n => atNode q n (index q n r)) atTop (𝓝 r.toNNReal) ∧
    Tendsto (fun n => atNode q n (index q n r+1)) atTop (𝓝 r.toNNReal) := by
  have left (n) := (selected p n hr).2.1
  have right (n) := (selected p n hr).2.2
  have dist (n) := q.grid.step n (index q n r)
  simp only [Real.dist_eq] at dist
  have h₁ : Tendsto (fun n => q.time n (index q n r)) atTop (𝓝 r) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) q.grid.small
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (left n))]
    exact (by linarith [right n] : -(q.time n (index q n r) - r) ≤
      q.time n (index q n r+1) - q.time n (index q n r)).trans
        ((le_abs_self _).trans (dist n))
  have h₂ : Tendsto (fun n => q.time n (index q n r+1)) atTop (𝓝 r) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) q.grid.small
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (right n))]
    exact (sub_le_sub_left (left n).le _).trans ((le_abs_self _).trans (dist n))
  exact ⟨(continuous_real_toNNReal.tendsto r).comp h₁,
    (continuous_real_toNNReal.tendsto r).comp h₂⟩

end OrderChain.Innovations
#check OrderChain.Innovations.selected
#print axioms OrderChain.Innovations.node_close
