import Unified.Joint104.Product
import Unified.Joint104.Edits

namespace Joint104.Raw
open Literal

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

theorem offsets : edits.map Group.signed = Offset.panels.map Offset.Entries.edits :=
  by decide +kernel

theorem atPanel {p : Nat} {g : Group} (e : edits[p]? = some g) :
    g.panel = p+1 ∧ g.Valid ∧ Table.edits p = g.signed := by
  have vals := congrArg (fun xs => xs[p]?) offsets
  have tag := congrArg (fun xs => xs[p]?) positions.1
  have hl : edits.length = 55 := by
    simpa using congrArg List.length positions.1
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
  rw [hl] at lt
  simp only [List.getElem?_map,e,Option.map_some] at vals
  have v : (Offset.panels[p]?.map Offset.Entries.edits) = some g.signed := vals.symm
  refine ⟨?_,positions.2 _ (List.mem_of_getElem? e),?_⟩
  · simpa [List.getElem?_map,e,List.getElem?_eq_getElem (show p < (List.range 55).length by simpa using lt)] using tag
  · simp [Table.edits,v]

theorem signedAt (g : Group) {i} (hi : 0 < i) :
    adjustment g i = Offset.pick i g.signed := by
  unfold adjustment Offset.pick
  cases h : g.signed.find? (fun z => z.natAbs == i) with
  | none => rfl
  | some x =>
    have hv : x.natAbs = i := by have q := List.find?_some h; exact eq_of_beq q
    by_cases hx : x < 0
    · simp [hx,Int.sign_eq_neg_one_of_neg hx]
    · simp [hx,Int.sign_eq_one_of_pos (show 0 < x by omega)]

theorem transpose {p : Nat} {g : Group} (e : edits[p]? = some g) (v i x b : Nat) (z : Int) :
    table g v i x b z = Offset.tableValue z (Table.address p v x b i) (Table.edits p) := by
  obtain ⟨tag,_,vals⟩ := atPanel e
  have eq : ((((g.panel-1)*22+v)*20+i)*13+x)*19+b+1 = Table.address p v x b i := by
    unfold Table.address
    omega
  unfold table Offset.tableValue
  dsimp only
  rw [eq,vals,signedAt g (by unfold Table.address; omega)]

#print axioms transpose
end Joint104.Raw
