import Unified.Joint104.Full23At0
import Unified.Joint104.Full23At5
import Unified.Joint104.Full23At10
import Unified.Joint104.Full23At15
import Unified.Joint104.Full23At20
import Unified.Joint104.Full23At25
import Unified.Joint104.Full23At30
import Unified.Joint104.Full23At35
import Unified.Joint104.Full23At40
import Unified.Joint104.Full23At45
import Unified.Joint104.Full23At50

namespace Joint104.Control
open Literal
set_option maxRecDepth 65536
set_option maxHeartbeats 180000000

theorem positive23 (p : Nat) (hp : 0 < p) (up : p ≤ 55) :
    PositivePanel box23 Local.inputs[21] data21 Leaves.box23 p := by
  by_cases h1 : p ≤ 5
  · exact Full23At0.block p (by omega) h1
  by_cases h2 : p ≤ 10
  · exact Full23At5.block p (by omega) h2
  by_cases h3 : p ≤ 15
  · exact Full23At10.block p (by omega) h3
  by_cases h4 : p ≤ 20
  · exact Full23At15.block p (by omega) h4
  by_cases h5 : p ≤ 25
  · exact Full23At20.block p (by omega) h5
  by_cases h6 : p ≤ 30
  · exact Full23At25.block p (by omega) h6
  by_cases h7 : p ≤ 35
  · exact Full23At30.block p (by omega) h7
  by_cases h8 : p ≤ 40
  · exact Full23At35.block p (by omega) h8
  by_cases h9 : p ≤ 45
  · exact Full23At40.block p (by omega) h9
  by_cases h10 : p ≤ 50
  · exact Full23At45.block p (by omega) h10
  exact Full23At50.block p (by omega) up
#print axioms positive23
end Joint104.Control
