import V19RealSource

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 630000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI


theorem span_pos (j : ℕ) : 0 < (Width.span j).d := by
  unfold Width.span
  split <;> dsimp only <;> positivity

theorem span_lo (j : ℕ) :
    ((Width.span j).a:ℝ) / (Width.span j).d = edge j := by
  by_cases e : j < 50
  · rw [Width.span,ite_eq_left e,edge,ite_eq_left e]
    dsimp only
    push_cast
    rw [pow_add,div_pow]
    ring
  · rw [Width.span,ite_eq_right e,edge,ite_eq_right e]
    dsimp only
    rw [Nat.cast_sub (by omega : 45 ≤ j), Nat.cast_sub (by omega : 50 ≤ j)]
    push_cast
    ring

theorem span_hi (i : Fin 55) :
    ((Width.span i).b:ℝ) / (Width.span i).d = edge (i.val+1) := by
  have h := Width.panelSequence.2 i i.isLt
  simp only [Width.validSpan,decide_eq_true_eq] at h
  have u := h.2.2.2.1
  by_cases e : i.val < 54
  · rw [ite_eq_left e] at u
    rw [←span_lo]
    apply (div_eq_div_iff (by exact_mod_cast (span_pos i).ne')
      (by exact_mod_cast (span_pos (i.val+1)).ne')).2
    exact_mod_cast u
  · rw [ite_eq_right e] at u
    rw [u,div_self (by exact_mod_cast (span_pos i).ne'),show i.val+1=55 by omega,edge_final]

theorem amp_at (i : Fin 55) (j : Fin 22) :
    Holds (Upstream.amplitudeNode i (Cardinal.node 22 j)) (Unified.Local19.amplitudeNode i j) := by
  have t := point_at j (Width.span i).a (Width.span i).b _ (span_pos i)
  rw [span_lo,span_hi] at t
  exact t

#print axioms amp_at
end V19Receipt
