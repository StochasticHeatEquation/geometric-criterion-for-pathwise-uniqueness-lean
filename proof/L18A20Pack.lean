import V19Record
import L18A20Ordinary

/- Ordinary proof draft. Uses no archived namespace. Sign, index and scale
   identities retain the 19 coordinates used by the older consumer. -/
noncomputable section
namespace L18Link19
open Unified.Theory06

theorem low_part (a b q : ℕ) (h : a < b) :
    (a + b*q) % b = a ∧ (a+b*q)/b = q := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt h, zero_add]

def compact96 (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => z % (2^160) + 2^96 * compact96 (z / 2^160) n

theorem digit96 (z n : ℕ) (fit : ∀ i < n, z / (2^160)^i % (2^160) < 2^96)
    (i : ℕ) (hi : i < n) :
    compact96 z n / (2^96)^i % (2^96) = z / (2^160)^i % (2^160) := by
  induction n generalizing i z with
  | zero => omega
  | succ n ih =>
    have h0 : z % (2^160) < 2^96 := by simpa using fit 0 (by omega)
    obtain ⟨lo,upper⟩ := low_part _ _ (compact96 (z / 2^160) n) h0
    cases i with
    | zero => simpa [compact96] using lo
    | succ i =>
      rw [compact96,pow_succ' (2^96 : ℕ) i, ← Nat.div_div_eq_div_mul,upper]
      rw [pow_succ' (2^160 : ℕ) i, ← Nat.div_div_eq_div_mul]
      apply ih
      · intro j hj
        rw [Nat.div_div_eq_div_mul, ← pow_succ' (2^160 : ℕ) j]
        exact fit (j+1) (by omega)
      · omega

theorem signed96 (w : ℕ) (r : L29Rows.IntegerRow)
    (fit : ∀ i < 19, w / (2^160)^i % (2^160) < 2^96)
    (meaning : ∀ i : Fin 19, (w / (2^160)^i.val % (2^160) : ℕ) - (2^95:ℤ) = r i) :
    V19Row.word96 (compact96 w 19) r := by
  intro i
  rw [Packed.signed, Nat.shiftRight_eq_div_pow, pow_mul, digit96 w 19 fit i.val i.isLt]
  exact meaning i

/-- Preserve a source multiplier as one field whenever it fits. The last
    branch accounts for an arbitrary natural multiplicity if needed. It
    changes no parser field or source event. It is used only in a proof of an
    existential Legacy.total representation. -/
theorem prepend_weight (S : ℕ → Prop) (x : ℕ) (src : S x)
    (xs : List ℕ) (bits : ℕ) (ok : ∀ w ∈ xs, S w) (c : ℕ) :
    ∃ ys b, (∀ w ∈ ys, S w) ∧
      ∀ i : ℕ, Packed.total i ys b =
        (c:ℤ) * Packed.signed 96 x i + Packed.total i xs bits := by
  by_cases small : c < 2^46
  · refine ⟨x::xs,1024*c+2^56*bits,?_,?_⟩
    · simpa using And.intro src ok
    intro i
    obtain ⟨lo,hi⟩ := low_part (1024*c) (2^56) bits (by omega)
    rw [Packed.total,lo,hi,Nat.mul_div_cancel_left _ (by decide : 0 < 1024)]
    rfl
  · clear small
    induction c with
    | zero => exact ⟨xs,bits,ok,fun i => by simp⟩
    | succ c ih =>
      obtain ⟨ys,b,h,e⟩ := ih
      refine ⟨x::ys,1024+2^56*b,?_,?_⟩
      · simpa using And.intro src h
      intro i
      obtain ⟨lo,hi⟩ := low_part 1024 (2^56) b (by decide)
      rw [Packed.total,lo,hi,e]
      norm_num
      ring

/-- Order follows the list, with no deduplication of repeated indices. -/
theorem total_of_sources (S : ℕ → Prop) (ps : List (ℕ × ℕ))
    (value : (ℕ × ℕ) → Fin 19 → ℤ)
    (src : ∀ w ∈ ps, ∃ x, S x ∧ V19Row.word96 x (value w)) :
    ∃ xs b, (∀ x ∈ xs, S x) ∧
      ∀ i : Fin 19, Packed.total i.val xs b =
        (ps.map fun w => (w.2:ℤ)*value w i).sum := by
  induction ps with
  | nil => exact ⟨[],0,by simp,fun _ => by simp [Packed.total]⟩
  | cons w ws ih =>
    obtain ⟨x,hx,word⟩ := src w List.mem_cons_self
    obtain ⟨xs,b,hb,ht⟩ := ih (fun y h => src y (List.mem_cons_of_mem _ h))
    obtain ⟨ys,c,hc,hs⟩ := prepend_weight S x hx xs b hb w.2
    exact ⟨ys,c,hc,fun i => by rw [hs,word i,ht,List.map_cons,List.sum_cons]⟩

#print axioms low_part
#print axioms digit96
#print axioms signed96
#print axioms prepend_weight
#print axioms total_of_sources
end L18Link19
end
