import Unified.Joint104.ShiftUseInitial
import Unified.Joint104.ShiftUsePage00
import Unified.Joint104.ShiftUsePage01
import Unified.Joint104.ShiftUsePage02
import Unified.Joint104.ShiftUsePage03
import Unified.Joint104.ShiftUsePage04
import Unified.Joint104.ShiftUsePage05
import Unified.Joint104.ShiftUsePage06
import Unified.Joint104.ShiftUsePage07
import Unified.Joint104.ShiftUsePage08
import Unified.Joint104.ShiftUsePage09
import Unified.Joint104.ShiftUsePage10
import Unified.Joint104.ShiftUsePage11
import Unified.Joint104.ShiftUsePage12
import Unified.Joint104.ShiftUsePage13
import Unified.Joint104.ShiftUsePage14
import Unified.Joint104.ShiftUsePage15
import Unified.Joint104.ShiftUsePage16
import Unified.Joint104.ShiftUsePage17
import Unified.Joint104.ShiftUsePage18
import Unified.Joint104.ShiftUsePage19
import Unified.Joint104.ShiftUsePage20
import Unified.Joint104.ShiftUsePage21
import Unified.Joint104.ShiftUsePage22
import Unified.Joint104.AllScale

namespace Joint104.Base
open Theory01 Theory01.Framing Theory01.Usage

theorem shiftedAll : scan shifted specs lines = true :=
  mergeScan shiftedInitial (mergeScan (mergeScan (mergeScan (mergeScan shiftedPage00 shiftedPage01) (mergeScan shiftedPage02 (mergeScan shiftedPage03 shiftedPage04))) (mergeScan (mergeScan shiftedPage05 (mergeScan shiftedPage06 shiftedPage07)) (mergeScan shiftedPage08 (mergeScan shiftedPage09 shiftedPage10)))) (mergeScan (mergeScan (mergeScan shiftedPage11 (mergeScan shiftedPage12 shiftedPage13)) (mergeScan shiftedPage14 (mergeScan shiftedPage15 shiftedPage16))) (mergeScan (mergeScan shiftedPage17 (mergeScan shiftedPage18 shiftedPage19)) (mergeScan shiftedPage20 (mergeScan shiftedPage21 shiftedPage22)))))

#print axioms shiftedAll
end Joint104.Base
