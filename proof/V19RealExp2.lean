import V19RealSeries2

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

open Unified.Theory07.Grid.Fixed (atPoint scale_pos ends scaled)

theorem squares_real {a : I} {x : ℝ} (h : Holds a (Real.exp x))
    (n : ℕ) : Holds (Trans.squares a n) (Real.exp (x*2^n)) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one,Trans.squares] using h
  | succ n ih =>
    rw [show x*2^(n+1)=x*2^n+x*2^n by ring,Real.exp_add,Trans.squares]
    exact ih.mul ih

theorem small_positive {n : ℤ} (hn : 0 ≤ n) :
    0 ≤ (n:ℝ)/Fixed.S/2^(Trans.halvings n) ∧
    (n:ℝ)/Fixed.S/2^(Trans.halvings n) ≤ 1/4 := by
  have hs : (0:ℝ)<Fixed.S := scale_pos
  have a : n.toNat < 2^(222+Trans.halvings n) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold Trans.halvings; omega))
  have hi : (n:ℝ) < 2^(222+Trans.halvings n) := by
    have t : (n.toNat:ℤ)=n := by omega
    have b : (n.toNat:ℤ)<2^(222+Trans.halvings n) := by exact_mod_cast a
    rw [t] at b
    exact_mod_cast b
  rw [pow_add] at hi
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(Trans.halvings n)),div_le_iff₀ hs]
  unfold Fixed.S
  push_cast
  linarith only [hi]

theorem exp_pos_real {n : ℤ} (hn : 0 ≤ n) :
    Holds (Trans.expAt n) (Real.exp ((n:ℝ)/Fixed.S)) := by
  let k := Trans.halvings n
  let z := Fixed.divInt ⟨n,n⟩ (2^k)
  let t := (n:ℝ)/Fixed.S/2^k
  have hz : Holds z t := by
    have h := divInt_mem (atPoint n) (by positivity : 0 < (2:ℤ)^k)
    push_cast at h
    exact h
  have small := small_positive hn
  have h := (old_exp_terms hz 42 0 rfl).eps
    (Unified.Theory07.Grid.Series.taylor_tail small.1 small.2)
  have g := squares_real (a:=Fixed.add (Trans.expTerms z 42) ⟨0,1⟩) h k
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^Trans.halvings n ≠ 0)] at g
  rw [Trans.expAt,ite_eq_right (not_lt.mpr hn)]
  exact g

theorem exp_time {t : I} {x : ℝ} (h : inside (toGrid t) x) (ht : t ∈ times507) :
    inside (toGrid (Trans.expGrid t)) (Real.exp x) := by
  obtain ⟨l,m,_⟩ := exponentDeck.2.2 t ht
  have a := scaled.mp (exp_pos_real l.le)
  have b := scaled.mp (exp_pos_real (l.le.trans m))
  exact scaled.mpr ⟨a.1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (ends h).1) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (ends h).2) scale_pos.le).trans b.2⟩

theorem joint_position (p : JointRow) {t : I} (h : times507[joint p]? = some t) :
    inside (toGrid t) (actualL.rule.jointNode p) := by
  have len : (Cardinal.nodes 32).length = 32 := by simp [Cardinal.nodes]
  cases p with
  | inl j =>
    have hj : j.val < 32 := j.isLt
    rw [times507,joint,List.getElem?_append_left (by omega),Cardinal.nodes,List.getElem?_map] at h
    simp only [List.getElem?_range,hj,Option.map_some] at h
    have e := Option.some.inj h
    subst t
    change inside _ (Unified.Local19.node 0 1 32 j)
    simpa only [Unified.Local19.node,
       sub_zero,one_mul,zero_add] using old_node_mem (n:=32) j
  | inr p =>
    rw [times507,joint,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
      Upstream.residual,List.getElem?_map,List.getElem?_drop] at h
    obtain ⟨m,e,eq⟩ := Option.map_eq_some_iff.mp h
    rw [←eq]
    exact (mesh_last p e).1

#print axioms joint_position
#print axioms exp_time
end V19Receipt
