import Unified.Joint104.MemoWords

-- Upstream/Words5
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base5 : List (List Nat) := transposeMemo% data5,data6,data7,data8,data9
end Joint104.Literal.ControlPack
