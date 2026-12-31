import Unified.Joint104.YoungInitial
import Unified.Joint104.YoungPage00
import Unified.Joint104.YoungPage01
import Unified.Joint104.YoungPage02
import Unified.Joint104.YoungPage03
import Unified.Joint104.YoungPage04
import Unified.Joint104.YoungPage05
import Unified.Joint104.YoungPage06
import Unified.Joint104.YoungPage07
import Unified.Joint104.YoungPage08
import Unified.Joint104.YoungPage09
import Unified.Joint104.YoungPage10
import Unified.Joint104.YoungPage11
import Unified.Joint104.YoungPage12
import Unified.Joint104.YoungPage13
import Unified.Joint104.YoungPage14
import Unified.Joint104.YoungPage15
import Unified.Joint104.YoungPage16
import Unified.Joint104.YoungPage17
import Unified.Joint104.YoungPage18
import Unified.Joint104.YoungPage19
import Unified.Joint104.YoungPage20
import Unified.Joint104.YoungPage21
import Unified.Joint104.YoungPage22
import Unified.Joint104.AllScale

namespace Joint104.Base
open Joint104.Power
open Theory01 Theory01.Framing Theory01.Usage

theorem agreesAll : scan agrees specs lines = true :=
  mergeScan agreesInitial (mergeScan (mergeScan (mergeScan (mergeScan agreesPage00 agreesPage01) (mergeScan agreesPage02 (mergeScan agreesPage03 agreesPage04))) (mergeScan (mergeScan agreesPage05 (mergeScan agreesPage06 agreesPage07)) (mergeScan agreesPage08 (mergeScan agreesPage09 agreesPage10)))) (mergeScan (mergeScan (mergeScan agreesPage11 (mergeScan agreesPage12 agreesPage13)) (mergeScan agreesPage14 (mergeScan agreesPage15 agreesPage16))) (mergeScan (mergeScan agreesPage17 (mergeScan agreesPage18 agreesPage19)) (mergeScan agreesPage20 (mergeScan agreesPage21 agreesPage22)))))

#print axioms agreesAll
end Joint104.Base
