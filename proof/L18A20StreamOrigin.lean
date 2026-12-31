import Unified.Joint104.FiveTests

namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
set_option maxRecDepth 32768

theorem stream_of_acceptance (a : Joint104.Acceptance) (d : Data)
    (h : d ∈ payload.data) : Dual.Stream d := a.streams d h

#print axioms stream_of_acceptance
end L18Link19
