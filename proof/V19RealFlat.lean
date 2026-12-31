import V19RealC

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

theorem tile_length {α : Type} (f : ℕ → List α) {k : ℕ}
    (hk : ∀ i, (f i).length = k) (n : ℕ) :
    ((List.range n).flatMap f).length = n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,ih,hk]
    exact (Nat.succ_mul n k).symm

theorem tile_at {α : Type} (f : ℕ → List α) {k : ℕ}
    (hk : ∀ i, (f i).length = k) {n i j : ℕ} (hi : i < n) (hj : j < k) :
    ((List.range n).flatMap f)[i*k+j]? = (f i)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases eq : i = n
    · subst i
      rw [List.getElem?_append_right, tile_length f hk,Nat.add_sub_cancel_left]
      rw [tile_length f hk]
      omega
    · rw [List.getElem?_append_left,ih (by omega)]
      rw [tile_length f hk]
      have h := Nat.mul_le_mul_right k (show i+1 ≤ n by omega)
      rw [Nat.succ_mul] at h
      omega

#print axioms tile_at
end V19Receipt
