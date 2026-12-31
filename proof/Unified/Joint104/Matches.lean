import Unified.Joint104.MatchInitial
import Unified.Joint104.MatchPage00
import Unified.Joint104.MatchPage01
import Unified.Joint104.MatchPage02
import Unified.Joint104.MatchPage03
import Unified.Joint104.MatchPage04
import Unified.Joint104.MatchPage05
import Unified.Joint104.MatchPage06
import Unified.Joint104.MatchPage07
import Unified.Joint104.MatchPage08
import Unified.Joint104.MatchPage09
import Unified.Joint104.MatchPage10
import Unified.Joint104.MatchPage11
import Unified.Joint104.MatchPage12
import Unified.Joint104.MatchPage13
import Unified.Joint104.MatchPage14
import Unified.Joint104.MatchPage15
import Unified.Joint104.MatchPage16
import Unified.Joint104.MatchPage17
import Unified.Joint104.MatchPage18
import Unified.Joint104.MatchPage19
import Unified.Joint104.MatchPage20
import Unified.Joint104.MatchPage21
import Unified.Joint104.MatchPage22

namespace Joint104.Dual
open Theory01 Theory01.Framing
theorem matchesAll : Checks base specs rows :=
  joinChecks matchesInitial (joinChecks (joinChecks (joinChecks (joinChecks matchesPage00 matchesPage01) (joinChecks matchesPage02 (joinChecks matchesPage03 matchesPage04))) (joinChecks (joinChecks matchesPage05 (joinChecks matchesPage06 matchesPage07)) (joinChecks matchesPage08 (joinChecks matchesPage09 matchesPage10)))) (joinChecks (joinChecks (joinChecks matchesPage11 (joinChecks matchesPage12 matchesPage13)) (joinChecks matchesPage14 (joinChecks matchesPage15 matchesPage16))) (joinChecks (joinChecks matchesPage17 (joinChecks matchesPage18 matchesPage19)) (joinChecks matchesPage20 (joinChecks matchesPage21 matchesPage22)))))
#print axioms matchesAll
end Joint104.Dual
