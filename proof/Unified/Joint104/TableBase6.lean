import Unified.Joint104.PackSlice
import Unified.Joint104.Data6
namespace Joint104.Literal.Block.TablePart6
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 64171683 26959941225371052242762416687976087930264257043747997274549888216322 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959941225371052242762416687976087930264257043747997274549888216322
theorem sorted : Sorted (Table.edits 6) :=
  (Offset.ordered.2.2 Offset.panel6 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart6
