import Unified.Joint104.MemoWords

-- Upstream/Words20
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base20 : List (List Nat) := transposeMemo% data20,data21,data22,data23,data24
end Joint104.Literal.ControlPack
