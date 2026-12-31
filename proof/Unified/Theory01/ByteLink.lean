import Unified.Theory01.SourceRead
import Unified.Theory01.Projection

namespace Theory01.Block5

def symbols := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".toList

theorem symbols_spec : symbols.length = 62 ∧ symbols.Nodup := by decide +kernel

/-- Compare the decoder's numerical symbol codes with the literal alphabet
in the manuscript, including the case split at the continuation digit. -/
theorem symbol_index {c : Char} {k : Nat} (h : symbol c.toNat = some k) :
    symbols[k]? = some c := by
  have small : c.toNat < 128 := by
    unfold symbol at h
    split at h
    · omega
    split at h
    · omega
    split at h
    · omega
    · contradiction
  have finite : (List.range 128).all (fun n => match symbol n with
      | none => true
      | some i => symbols[i]? == some (Char.ofNat n)) = true := by decide +kernel
  have v := List.all_eq_true.mp finite c.toNat (List.mem_range.mpr small)
  simp only [h,Char.ofNat_toNat,beq_iff_eq] at v
  exact v

theorem sourceAlphabet : ∀ c ∈ normalize raw,
    ∃ k, k < 62 ∧ symbols[k]? = some c ∧ symbol c.toNat = some k := by
  intro c hc
  obtain ⟨k,h,lt⟩ := digits c hc
  exact ⟨k,lt,symbol_index h,h⟩

open Framing Panel49 Sample

theorem sourcePanel {s : SourceRow} (hs : s ∈ bank.rows) :
    lookup paragraph s.group.val = some (six (specWords s),s.values) :=
  fromRecord (fullRow hs)

/-- The stream, matrices and all sampled base rows are still served
by one witness, now with direct lookup from the literal paragraph. -/
theorem jointSource :
    ∃ w : Witness, Records w ∧ Honors (project w) ∧ Complete bank (project w) ∧
      ValidReferences w ∧
      ∀ s ∈ bank.rows, Stored (project w) s ∧
        lookup paragraph s.group.val = some (six (specWords s),s.values) ∧
        ∀ i, keys[i]? = some (useSite.box.val,s.index) → i = s.group.val := by
  obtain ⟨w,hw,hg,hc,hv,hr⟩ := jointProjection
  exact ⟨w,hw,hg,hc,hv,fun s hs => ⟨(hr s hs).1,sourcePanel hs,(hr s hs).2.2⟩⟩

#print axioms sourceAlphabet
#print axioms jointSource
end Theory01.Block5
