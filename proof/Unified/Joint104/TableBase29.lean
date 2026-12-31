import Unified.Joint104.PackSlice
import Unified.Joint104.Data29
namespace Joint104.Literal.Block.TablePart29
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26898940468847034560780436961708466194840056802099011268557624247341 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26898940468847034560780436961708466194840056802099011268557624247341
theorem sorted : Sorted (Table.edits 29) :=
  (Offset.ordered.2.2 Offset.panel29 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart29
