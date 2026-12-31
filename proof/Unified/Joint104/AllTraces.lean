import Unified.Joint104.TracePage00
import Unified.Joint104.TracePage01
import Unified.Joint104.TracePage02
import Unified.Joint104.TracePage03
import Unified.Joint104.TracePage04
import Unified.Joint104.TracePage05
import Unified.Joint104.TracePage06
import Unified.Joint104.TracePage07
import Unified.Joint104.TracePage08
import Unified.Joint104.TracePage09
import Unified.Joint104.TracePage10
import Unified.Joint104.TracePage11
import Unified.Joint104.TracePage12
import Unified.Joint104.TracePage13
import Unified.Joint104.TracePage14
import Unified.Joint104.TracePage15
import Unified.Joint104.TracePage16
import Unified.Joint104.TracePage17
import Unified.Joint104.TracePage18
import Unified.Joint104.Ranges
import Unified.Joint104.AlignedLookup

namespace Joint104.Literal.AngularCompletion
open Joint104.Angular (entries)
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
theorem computed : Aligned entries Angular.bounds :=
  (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join page00 page01) page02) page03) page04) page05) page06) page07) page08) page09) page10) page11) page12) page13) page14) page15) page16) page17) page18)

theorem readOperand {i : Nat} {x} (hx : entries[i]? = some x) :
    ∃ e, Angular.bounds[i]? = some e ∧ Complete x e :=
  computed.atPosition hx

theorem eachOperand {x} (hx : x ∈ entries) :
    ∃ e ∈ Angular.bounds, Complete x e :=
  computed.atMember hx

#print axioms computed
#print axioms readOperand
#print axioms eachOperand
end Joint104.Literal.AngularCompletion
