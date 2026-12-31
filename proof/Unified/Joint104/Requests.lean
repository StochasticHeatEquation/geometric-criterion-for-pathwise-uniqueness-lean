import Unified.Theory01.UseProof

namespace Joint104.Angular
open Theory01 Theory01.Framing Theory01.Panel49

/-- Vertical edges in thousandths from cert-data, in box-number order.
Neither zero nor the omitted box 9 can yield a successful request. -/
def edges : List (Option Pair) := [
  none, some (322,340), some (322,334), some (295,315), some (180,240),
  some (0,110), some (260,315), some (0,180), some (340,372), none,
  some (180,295), some (295,372), some (372,435), some (435,500),
  some (372,410), some (410,435), some (0,180), some (110,180),
  some (0,110), some (110,180), some (180,240), some (180,240),
  some (240,280), some (240,280), some (240,280), some (240,280),
  some (280,315), some (280,295), some (280,295),
  some (295,315), some (295,315), some (315,340), some (315,340),
  some (315,322), some (315,322), some (340,372), some (340,350)]

def requested (x : ChoiceWords) : List Pair :=
  if x.2.2.1 < 0 then [] else
    match edges[x.1]? with
    | some (some (l,u)) => [(l,x.2.2.1.toNat),(u,x.2.2.1.toNat)]
    | _ => []

def levels : List Nat :=
  [0,110,180,240,260,280,295,315,322,334,340,350,372,410,435,500]

def encode (k : Pair) := 16*k.2 + levels.idxOf k.1
def decode (n : Nat) := ((levels[n%16]?).getD 501,n/16)
def exactCodes (xs : List Pair) := xs.all fun k => decide (decode (encode k) = k)
def bitmap (xs : List Pair) := Usage.bits (fun k => 2^encode k) xs

theorem bit_iff (xs : List Pair) (k : Pair) :
    (bitmap xs).testBit (encode k) = true ↔
      ∃ j ∈ xs, encode j = encode k := by
  simp only [bitmap,Usage.bits_iff,Nat.testBit_two_pow,decide_eq_true_eq]

theorem same {xs ys} (a : exactCodes xs = true) (b : exactCodes ys = true)
    (e : bitmap xs = bitmap ys) {k} (h : k ∈ xs) : k ∈ ys := by
  have v := (bit_iff xs k).mpr ⟨k,h,rfl⟩
  rw [e] at v
  obtain ⟨j,jmem,eq⟩ := (bit_iff ys k).mp v
  have hj : decode (encode j) = j := of_decide_eq_true (List.all_eq_true.mp b j jmem)
  have hk : decode (encode k) = k := of_decide_eq_true (List.all_eq_true.mp a k h)
  rw [eq,hk] at hj
  exact hj.symm ▸ jmem

set_option maxRecDepth 100000
set_option maxHeartbeats 128000000

theorem allKeys :
    exactCodes angleKeys = true ∧ exactCodes (specs.flatMap requested) = true ∧
    bitmap angleKeys = bitmap (specs.flatMap requested) := by decide +kernel

theorem used_iff (k : Pair) : k ∈ angleKeys ↔ ∃ x ∈ specs, k ∈ requested x := by
  rw [← List.mem_flatMap]
  obtain ⟨a,b,e⟩ := allKeys
  exact ⟨same a b e,same b a e.symm⟩

def legalChoice (x : ChoiceWords) : Bool :=
  match edges[x.1]? with
  | some (some (l,u)) => decide (l < u ∧ u ≤ 500 ∧ -1 ≤ x.2.2.1)
  | _ => false

theorem legal : specs.all legalChoice = true := by decide +kernel

theorem demands {x} (hx : x ∈ specs) :
    ∃ l u : Nat, edges[x.1]? = some (some (l,u)) ∧ l < u ∧ u ≤ 500 ∧
      (x.2.2.1 = -1 ∨ (0 ≤ x.2.2.1 ∧
        (l,x.2.2.1.toNat) ∈ angleKeys ∧ (u,x.2.2.1.toNat) ∈ angleKeys)) := by
  have h := List.all_eq_true.mp legal x hx
  unfold legalChoice at h
  split at h
  · rename_i l u e
    simp only [decide_eq_true_eq] at h
    refine ⟨l,u,e,h.1,h.2.1,?_⟩
    by_cases neg : x.2.2.1 < 0
    · exact .inl (by omega)
    · refine .inr ⟨by omega,(used_iff _).mpr ⟨x,hx,?_⟩,(used_iff _).mpr ⟨x,hx,?_⟩⟩ <;>
        simp [requested,e,neg]
  · contradiction

#print axioms used_iff
#print axioms demands
end Joint104.Angular
