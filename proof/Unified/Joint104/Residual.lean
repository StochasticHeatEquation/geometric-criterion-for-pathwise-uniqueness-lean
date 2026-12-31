import Unified.Joint104.AllRuns
import Unified.Joint104.Matches
import Unified.Joint104.Semantics

namespace Joint104.Dual
open Theory01.Usage

theorem allVerified (d : Data) (hd : d ∈ payload.data) :
    (∀ l ∈ leaves d.box, Literal.Lanes.VerifiedLeaf l) ∧
      VerifiedTrace (base d.box) d (script (leaves d.box)) none (visits d) :=
  visited matchesAll fullReplay hd

#print axioms allVerified
end Joint104.Dual
