import Unified.Joint104.SharpInitial
import Unified.Joint104.SharpPage00
import Unified.Joint104.SharpPage01
import Unified.Joint104.SharpPage02
import Unified.Joint104.SharpPage03
import Unified.Joint104.SharpPage04
import Unified.Joint104.SharpPage05
import Unified.Joint104.SharpPage06
import Unified.Joint104.SharpPage07
import Unified.Joint104.SharpPage08
import Unified.Joint104.SharpPage09
import Unified.Joint104.SharpPage10
import Unified.Joint104.SharpPage11
import Unified.Joint104.SharpPage12
import Unified.Joint104.SharpPage13
import Unified.Joint104.SharpPage14
import Unified.Joint104.SharpPage15
import Unified.Joint104.SharpPage16
import Unified.Joint104.SharpPage17
import Unified.Joint104.SharpPage18
import Unified.Joint104.SharpPage19
import Unified.Joint104.SharpPage20
import Unified.Joint104.SharpPage21
import Unified.Joint104.SharpPage22
import Unified.Joint104.AllScale

namespace Joint104.Base
open Joint104.Energy
open Theory01 Theory01.Framing Theory01.Usage

theorem energiesAll : scan energies specs lines = true :=
  mergeScan energiesInitial (mergeScan (mergeScan (mergeScan (mergeScan energiesPage00 energiesPage01) (mergeScan energiesPage02 (mergeScan energiesPage03 energiesPage04))) (mergeScan (mergeScan energiesPage05 (mergeScan energiesPage06 energiesPage07)) (mergeScan energiesPage08 (mergeScan energiesPage09 energiesPage10)))) (mergeScan (mergeScan (mergeScan energiesPage11 (mergeScan energiesPage12 energiesPage13)) (mergeScan energiesPage14 (mergeScan energiesPage15 energiesPage16))) (mergeScan (mergeScan energiesPage17 (mergeScan energiesPage18 energiesPage19)) (mergeScan energiesPage20 (mergeScan energiesPage21 energiesPage22)))))

#print axioms energiesAll
end Joint104.Base
