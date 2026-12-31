import Unified.Joint104.Source
import Unified.Joint104.Paths01
import Unified.Joint104.Paths02
import Unified.Joint104.Paths03
import Unified.Joint104.Paths04
import Unified.Joint104.Paths05
import Unified.Joint104.Paths06
import Unified.Joint104.Paths07
import Unified.Joint104.Paths08
import Unified.Joint104.Paths10
import Unified.Joint104.Paths11
import Unified.Joint104.Paths12
import Unified.Joint104.Paths13
import Unified.Joint104.Paths14
import Unified.Joint104.Paths15
import Unified.Joint104.Paths16
import Unified.Joint104.Paths17
import Unified.Joint104.Paths18
import Unified.Joint104.Paths19
import Unified.Joint104.Paths20
import Unified.Joint104.Paths21
import Unified.Joint104.Paths22
import Unified.Joint104.Paths23
import Unified.Joint104.Paths24
import Unified.Joint104.Paths25
import Unified.Joint104.Paths26
import Unified.Joint104.Paths27
import Unified.Joint104.Paths28
import Unified.Joint104.Paths29
import Unified.Joint104.Paths30
import Unified.Joint104.Paths31
import Unified.Joint104.Paths32
import Unified.Joint104.Paths33
import Unified.Joint104.Paths34
import Unified.Joint104.Paths35
import Unified.Joint104.Paths36

namespace Joint104
open Theory01 Theory01.Usage

def projectEnds (m : Band) : Ends := ⟨m.a,m.b,m.c,m.d⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 64000000 in
theorem heads :
    (many readBand 67 matrices).map (fun z => z.1.map projectEnds) = some endpoints := by
  decide +kernel

theorem checkedPaths : Ordered endpoints stream 35 := by
  exact prepend paths01 (prepend paths02 (prepend paths03 (prepend paths04 (prepend paths05 (prepend paths06 (prepend paths07 (prepend paths08 (prepend paths10 (prepend paths11 (prepend paths12 (prepend paths13 (prepend paths14 (prepend paths15 (prepend paths16 (prepend paths17 (prepend paths18 (prepend paths19 (prepend paths20 (prepend paths21 (prepend paths22 (prepend paths23 (prepend paths24 (prepend paths25 (prepend paths26 (prepend paths27 (prepend paths28 (prepend paths29 (prepend paths30 (prepend paths31 (prepend paths32 (prepend paths33 (prepend paths34 (prepend paths35 (prepend paths36 (ordered_nil endpoints)))))))))))))))))))))))))))))))))))

/-- Same payload as the matrix, base, and weight lookups. -/
theorem traversal :
    ∀ d ∈ payload.data, ∀ es ∈ d.panels,
      Runs (payload.bands.map projectEnds) [.parameter] es := by
  obtain ⟨ms,r,_,_⟩ := dictionary
  obtain ⟨ds,t,paths⟩ := checkedPaths
  have same : payload = ⟨ms,ds⟩ := Option.some.inj (certified.literal.symm.trans (decode r t))
  have hs := heads
  rw [r,Option.map_some] at hs
  have eq : ms.map projectEnds = endpoints := Option.some.inj hs
  rw [same]
  change ∀ d ∈ ds, ∀ es ∈ d.panels, Runs (ms.map projectEnds) [.parameter] es
  rw [eq]
  exact paths

#print axioms traversal
end Joint104
