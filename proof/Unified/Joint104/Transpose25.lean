import Unified.Joint104.MemoWords

-- Upstream/Words25
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base25 : List (List Nat) := transposeMemo% data25,data26,data27,data28,data29
end Joint104.Literal.ControlPack
