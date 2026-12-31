import Unified.Joint104.PreCell703
import Unified.Joint104.PreCell704
import Unified.Joint104.PreCell705
import Unified.Joint104.PreCell706
import Unified.Joint104.PreCell707
import Unified.Joint104.PreCell708
import Unified.Joint104.PreCell709
import Unified.Joint104.PreCell710
import Unified.Joint104.PreCell711
import Unified.Joint104.PreCell712
import Unified.Joint104.PreCell713
import Unified.Joint104.PreCell714
import Unified.Joint104.PreCell715
import Unified.Joint104.PreCell716
import Unified.Joint104.PreCell717
import Unified.Joint104.PreCell718
import Unified.Joint104.PreCell719
import Unified.Joint104.PreCell720
import Unified.Joint104.PreCell721

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch703 (i : Nat) (h : 703 ≤ i) (u : i < 722) : ∀ j < 247, PreWeight i j := by
  have e : i = 703 ∨ i = 704 ∨ i = 705 ∨ i = 706 ∨ i = 707 ∨ i = 708 ∨ i = 709 ∨ i = 710 ∨ i = 711 ∨ i = 712 ∨ i = 713 ∨ i = 714 ∨ i = 715 ∨ i = 716 ∨ i = 717 ∨ i = 718 ∨ i = 719 ∨ i = 720 ∨ i = 721 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell703.result
  · exact PreCell704.result
  · exact PreCell705.result
  · exact PreCell706.result
  · exact PreCell707.result
  · exact PreCell708.result
  · exact PreCell709.result
  · exact PreCell710.result
  · exact PreCell711.result
  · exact PreCell712.result
  · exact PreCell713.result
  · exact PreCell714.result
  · exact PreCell715.result
  · exact PreCell716.result
  · exact PreCell717.result
  · exact PreCell718.result
  · exact PreCell719.result
  · exact PreCell720.result
  · exact PreCell721.result
#print axioms PreBatch703
end Joint104.Literal.Upstream
