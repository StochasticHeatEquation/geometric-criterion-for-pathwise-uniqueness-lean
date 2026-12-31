import Unified.Joint104.MemoWords

-- Upstream/Words35
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base35 : List (List Nat) := transposeMemo% data35,data36,data37,data38,data39
end Joint104.Literal.ControlPack
