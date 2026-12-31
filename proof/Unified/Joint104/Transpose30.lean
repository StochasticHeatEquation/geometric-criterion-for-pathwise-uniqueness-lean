import Unified.Joint104.MemoWords

-- Upstream/Words30
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base30 : List (List Nat) := transposeMemo% data30,data31,data32,data33,data34
end Joint104.Literal.ControlPack
