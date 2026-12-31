import Unified.Joint104.MemoWords

-- Upstream/Words40
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base40 : List (List Nat) := transposeMemo% data40,data41,data42,data43,data44
end Joint104.Literal.ControlPack
