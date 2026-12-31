import Unified.Joint104.Ranges00
import Unified.Joint104.Ranges01
import Unified.Joint104.Ranges02
import Unified.Joint104.Ranges03
import Unified.Joint104.Ranges04
import Unified.Joint104.Ranges05
import Unified.Joint104.Ranges06
import Unified.Joint104.Ranges07
import Unified.Joint104.Ranges08
import Unified.Joint104.Ranges09
import Unified.Joint104.Ranges10
import Unified.Joint104.Ranges11
import Unified.Joint104.Ranges12
import Unified.Joint104.Ranges13
import Unified.Joint104.Ranges14
import Unified.Joint104.Ranges15
import Unified.Joint104.Ranges16
import Unified.Joint104.Ranges17
import Unified.Joint104.Ranges18
import Unified.Joint104.Dictionary
namespace Joint104.Literal.Angular
open Joint104.Angular (entries family)
def bounds := bounds00 ++ bounds01 ++ bounds02 ++ bounds03 ++ bounds04 ++ bounds05 ++ bounds06 ++ bounds07 ++ bounds08 ++ bounds09 ++ bounds10 ++ bounds11 ++ bounds12 ++ bounds13 ++ bounds14 ++ bounds15 ++ bounds16 ++ bounds17 ++ bounds18
theorem all : run entries bounds = true :=
  append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (ran00) ran01) ran02) ran03) ran04) ran05) ran06) ran07) ran08) ran09) ran10) ran11) ran12) ran13) ran14) ran15) ran16) ran17) ran18
theorem extents {x} (hx : x ∈ entries) :
    ∃ e ∈ bounds, ∃ g, family x.out.family = some g ∧
      Bounds (guardOf x g) e ∧ Orientation (guardOf x g) e := cover all hx
#print axioms extents
end Joint104.Literal.Angular
