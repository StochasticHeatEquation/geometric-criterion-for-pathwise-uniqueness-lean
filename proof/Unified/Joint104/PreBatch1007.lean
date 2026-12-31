import Unified.Joint104.PreCell1007
import Unified.Joint104.PreCell1008
import Unified.Joint104.PreCell1009
import Unified.Joint104.PreCell1010
import Unified.Joint104.PreCell1011
import Unified.Joint104.PreCell1012
import Unified.Joint104.PreCell1013
import Unified.Joint104.PreCell1014
import Unified.Joint104.PreCell1015
import Unified.Joint104.PreCell1016
import Unified.Joint104.PreCell1017
import Unified.Joint104.PreCell1018
import Unified.Joint104.PreCell1019
import Unified.Joint104.PreCell1020
import Unified.Joint104.PreCell1021
import Unified.Joint104.PreCell1022
import Unified.Joint104.PreCell1023
import Unified.Joint104.PreCell1024
import Unified.Joint104.PreCell1025

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1007 (i : Nat) (h : 1007 ≤ i) (u : i < 1026) : ∀ j < 247, PreWeight i j := by
  have e : i = 1007 ∨ i = 1008 ∨ i = 1009 ∨ i = 1010 ∨ i = 1011 ∨ i = 1012 ∨ i = 1013 ∨ i = 1014 ∨ i = 1015 ∨ i = 1016 ∨ i = 1017 ∨ i = 1018 ∨ i = 1019 ∨ i = 1020 ∨ i = 1021 ∨ i = 1022 ∨ i = 1023 ∨ i = 1024 ∨ i = 1025 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1007.result
  · exact PreCell1008.result
  · exact PreCell1009.result
  · exact PreCell1010.result
  · exact PreCell1011.result
  · exact PreCell1012.result
  · exact PreCell1013.result
  · exact PreCell1014.result
  · exact PreCell1015.result
  · exact PreCell1016.result
  · exact PreCell1017.result
  · exact PreCell1018.result
  · exact PreCell1019.result
  · exact PreCell1020.result
  · exact PreCell1021.result
  · exact PreCell1022.result
  · exact PreCell1023.result
  · exact PreCell1024.result
  · exact PreCell1025.result
#print axioms PreBatch1007
end Joint104.Literal.Upstream
