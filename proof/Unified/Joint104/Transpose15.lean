import Unified.Joint104.MemoWords

-- Upstream/Words15
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base15 : List (List Nat) := transposeMemo% data15,data16,data17,data18,data19
end Joint104.Literal.ControlPack
