import Unified.Joint104.PackSlice
import Unified.Joint104.Data38
namespace Joint104.Literal.Block.TablePart38
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 24706532015231219455181073555820474101417327121555389517810465585139 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 24706532015231219455181073555820474101417327121555389517810465585139
theorem sorted : Sorted (Table.edits 38) :=
  (Offset.ordered.2.2 Offset.panel38 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart38
