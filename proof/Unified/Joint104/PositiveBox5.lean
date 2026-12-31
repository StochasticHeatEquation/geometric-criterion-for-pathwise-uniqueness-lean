import Unified.Joint104.Full5At0
import Unified.Joint104.Full5At5
import Unified.Joint104.Full5At10
import Unified.Joint104.Full5At15
import Unified.Joint104.Full5At20
import Unified.Joint104.Full5At25
import Unified.Joint104.Full5At30
import Unified.Joint104.Full5At35
import Unified.Joint104.Full5At40
import Unified.Joint104.Full5At45
import Unified.Joint104.Full5At50

namespace Joint104.Control
open Literal
set_option maxRecDepth 65536
set_option maxHeartbeats 180000000

theorem positive5 (p : Nat) (hp : 0 < p) (up : p ≤ 55) :
    PositivePanel box5 Local.inputs[4] data4 Leaves.box05 p := by
  by_cases h1 : p ≤ 5
  · exact Full5At0.block p (by omega) h1
  by_cases h2 : p ≤ 10
  · exact Full5At5.block p (by omega) h2
  by_cases h3 : p ≤ 15
  · exact Full5At10.block p (by omega) h3
  by_cases h4 : p ≤ 20
  · exact Full5At15.block p (by omega) h4
  by_cases h5 : p ≤ 25
  · exact Full5At20.block p (by omega) h5
  by_cases h6 : p ≤ 30
  · exact Full5At25.block p (by omega) h6
  by_cases h7 : p ≤ 35
  · exact Full5At30.block p (by omega) h7
  by_cases h8 : p ≤ 40
  · exact Full5At35.block p (by omega) h8
  by_cases h9 : p ≤ 45
  · exact Full5At40.block p (by omega) h9
  by_cases h10 : p ≤ 50
  · exact Full5At45.block p (by omega) h10
  exact Full5At50.block p (by omega) up
#print axioms positive5
end Joint104.Control
