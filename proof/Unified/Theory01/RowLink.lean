import Unified.Theory01.Sample
import Unified.Theory01.Cover

namespace Theory01

/-- Local certificates with the same prescribed reads cannot change the value
of any shared field, including fields other than the cited angular endpoints. -/
theorem Honors.unique {jobs} {x y : Archive jobs} (hx : Honors x) (hy : Honors y) :
    x = y := by
  funext a ha
  obtain ⟨i,f,hf,e⟩ := ha
  subst a
  exact (hx i f hf).trans (hy i f hf).symm

namespace Sample
/- Exact offset-binary representation of (2,812) from 97384126,
Arithmetic/Rows1.lean. These are inputs, not imported theorems. -/
def coefficients : Nat := 0x80000000000000000000000080000000000000000000000080000000000000000000000080000000000000000000000080000000000000000000000080000000000000000000000080000000000000e3aec7c295800000000000000f5c28f5c2800000000000000000000000800000000000002e147ae1478000000000000000000000008000000000000000000000008000000000000000000000008000000000000000000000007fffffffffffffc896c634737fffffffffffffafb1b3a8c48000000000000000000000007ffffffffffffcd2d8ed6da080000000000001b1c180794c
def lowers : Nat := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000071d763e14ae147ae147ae147ae147ae147ae147ae147ae147ae147ad80000000000000000000000007ae147ae147ae147ae147ae147ae147ae147ae147ae147ae147ae1480000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000170a3d70a3d70a3d70a3d70a3d70a3d70a3d70a3d70a3d70a3d70a3d800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffe44b631a3991bae303bd3eea2449c7efbcf1d22cebcc4d9874a4ed9a7fffffffffffffffffffffffd7d8d9d4624637a9786f05d8e6adb62b36ef292e8d63742adcfdddeb800000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffe696c76b6d00000000000000000000000000000000000000000000000800000000000000000000000d8e0c03ca613d7459160f1b5e90a244fca64f9602450a29a06cd2a01

def signedAt (bits data i : Nat) : Int :=
  Int.ofNat ((data >>> (bits*i)) % (2^bits)) - Int.ofNat (2^(bits-1))

def Column (r : Row) (i : Nat) : Prop :=
  let a := signedAt 96 coefficients i
  let l := signedAt 320 lowers i
  r.toArray[i]? = some a ∧
    a * 2^224 ≤ l * 2^41 ∧ l * 2^41 < (a+1) * 2^224

instance (r i) : Decidable (Column r i) := by
  unfold Column
  infer_instance

theorem columns : ∀ i < 19, Column selection.row i := by
  have h : (List.range 19).all (fun i => decide (Column selection.row i)) = true := by
    decide +kernel
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

/-- A positive event refers to a base row, not an appended interval row.
Its packed sparse representation and the independently stored support
coefficients agree coordinate by coordinate at one positive scale.
The origin and validity of the interval lower bounds are separate. -/
theorem commonScale :
    ∃ g : Archive jobs, Honors g ∧ (∀ g' : Archive jobs, Honors g' → g' = g) ∧
      (∀ n, 1360 ≤ n → n < 1368 → ∃ e, segment[n-1360]? = some e ∧
        e.index.val = n ∧ Linked g e) ∧
      SharedUse g selection low high useSite ∧ ReadsPair dual useSite ∧
      ∃ h, let r : Base := g (.row (useSite.box,useSite.index)) h
           decodeRow packed = some r.values ∧ (0 : Int) < 2^41 ∧
           ∀ i < 19, Column r.values i := by
  obtain ⟨g,hg,range,shared,raw,event⟩ := witness
  obtain ⟨h,e⟩ := shared.2.2.2.2.2.2
  refine ⟨g,hg,fun _ h' => Honors.unique h' hg,range,shared,event,h,?_⟩
  change decodeRow packed = some (g (.row (useSite.box,useSite.index)) h : Base).values ∧ (0 : Int) < 2^41 ∧
    ∀ i < 19, Column (g (.row (useSite.box,useSite.index)) h : Base).values i
  rw [e]
  exact ⟨raw,by decide,columns⟩

#print axioms Honors.unique
#print axioms columns
#print axioms commonScale
end Sample
end Theory01
