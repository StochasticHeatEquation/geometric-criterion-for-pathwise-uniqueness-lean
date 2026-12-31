import Unified.Joint104.DivWords

-- Upstream/Words50
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base50 : List (List Nat) := transposeMemo% data50,data51,data52,unpacked53,unpacked54
end Joint104.Literal.ControlPack
