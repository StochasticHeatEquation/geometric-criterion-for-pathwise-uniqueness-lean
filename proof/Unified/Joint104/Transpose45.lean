import Unified.Joint104.MemoWords

-- Upstream/Words45
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
noncomputable def base45 : List (List Nat) := transposeMemo% data45,data46,data47,data48,data49
end Joint104.Literal.ControlPack
