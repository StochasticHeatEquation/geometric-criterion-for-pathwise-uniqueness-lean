import Unified.Joint104.Full34At0
import Unified.Joint104.Full34At5
import Unified.Joint104.Full34At10
import Unified.Joint104.Full34At15
import Unified.Joint104.Full34At20
import Unified.Joint104.Full34At25
import Unified.Joint104.Full34At30
import Unified.Joint104.Full34At35
import Unified.Joint104.Full34At40
import Unified.Joint104.Full34At45
import Unified.Joint104.Full34At50

namespace Joint104.Control
open Literal
set_option maxRecDepth 65536
set_option maxHeartbeats 180000000

theorem positive34 (p : Nat) (hp : 0 < p) (up : p ≤ 55) :
    PositivePanel box34 Local.inputs[32] data32 Leaves.box34 p := by
  by_cases h1 : p ≤ 5
  · exact Full34At0.block p (by omega) h1
  by_cases h2 : p ≤ 10
  · exact Full34At5.block p (by omega) h2
  by_cases h3 : p ≤ 15
  · exact Full34At10.block p (by omega) h3
  by_cases h4 : p ≤ 20
  · exact Full34At15.block p (by omega) h4
  by_cases h5 : p ≤ 25
  · exact Full34At20.block p (by omega) h5
  by_cases h6 : p ≤ 30
  · exact Full34At25.block p (by omega) h6
  by_cases h7 : p ≤ 35
  · exact Full34At30.block p (by omega) h7
  by_cases h8 : p ≤ 40
  · exact Full34At35.block p (by omega) h8
  by_cases h9 : p ≤ 45
  · exact Full34At40.block p (by omega) h9
  by_cases h10 : p ≤ 50
  · exact Full34At45.block p (by omega) h10
  exact Full34At50.block p (by omega) up
#print axioms positive34
end Joint104.Control
