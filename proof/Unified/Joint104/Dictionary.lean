import Unified.Joint104.Entries00
import Unified.Joint104.Entries01
import Unified.Joint104.Entries02
import Unified.Joint104.Entries03
import Unified.Joint104.Entries04
import Unified.Joint104.Entries05
import Unified.Joint104.Entries06
import Unified.Joint104.Entries07
import Unified.Joint104.Entries08
import Unified.Joint104.Entries09
import Unified.Joint104.Entries10
import Unified.Joint104.Entries11
import Unified.Joint104.Entries12
import Unified.Joint104.Entries13
import Unified.Joint104.Entries14
import Unified.Joint104.Entries15
import Unified.Joint104.Entries16
import Unified.Joint104.Entries17
import Unified.Joint104.Entries18
import Unified.Theory01.Positions

namespace Joint104.Angular
open Theory01.Panel49
set_option maxRecDepth 64000
set_option maxHeartbeats 64000000

def entries := Entries00 ++ Entries01 ++ Entries02 ++ Entries03 ++ Entries04 ++ Entries05 ++ Entries06 ++ Entries07 ++ Entries08 ++ Entries09 ++ Entries10 ++ Entries11 ++ Entries12 ++ Entries13 ++ Entries14 ++ Entries15 ++ Entries16 ++ Entries17 ++ Entries18
theorem checks : entries.all accept = true := by
  simp only [entries,List.all_append,Bool.and_true,checkEntries00,checkEntries01,checkEntries02,checkEntries03,checkEntries04,checkEntries05,checkEntries06,checkEntries07,checkEntries08,checkEntries09,checkEntries10,checkEntries11,checkEntries12,checkEntries13,checkEntries14,checkEntries15,checkEntries16,checkEntries17,checkEntries18]

theorem projection : entries.map Entry.key = angleKeys := by decide +kernel

theorem count : entries.length = 2426 := by
  rw [← List.length_map (f := Entry.key),projection,lengths.1]

theorem valid {x} (hx : x ∈ entries) : Valid x := accept_sound (List.all_eq_true.mp checks x hx)

theorem onePosition {i j : Nat} {k} (a : (entries.map Entry.key)[i]? = some k)
    (b : (entries.map Entry.key)[j]? = some k) : i = j := by
  rw [projection] at a b
  exact unique_position literalOrder.1 a b

#print axioms valid
#print axioms projection
#print axioms onePosition
end Joint104.Angular
