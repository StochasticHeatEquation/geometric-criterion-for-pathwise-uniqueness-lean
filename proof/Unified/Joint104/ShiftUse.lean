import Unified.Joint104.Lookup
import Unified.Joint104.Trials

namespace Joint104.Base

def shifted := ShiftProof.use ShiftProof.atlas

theorem shifted_ok {c z} (ep : Angular.Endpoints c) (hf : c.2.2.1 ≠ -1)
    (h : shifted (spec c) z = true) : Shift.Derived (spec c) z :=
  ShiftProof.derived ShiftProof.certified ep hf h

#print axioms shifted_ok
end Joint104.Base
