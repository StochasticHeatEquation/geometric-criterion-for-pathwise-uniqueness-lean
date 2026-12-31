import Unified.Joint104.Transpose50

-- Upstream/Band52
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair52_0 : [0,1].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_2 : [2,3].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_4 : [4,5].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_6 : [6,7].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_8 : [8,9].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_10 : [10,11].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_12 : [12,13].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_14 : [14,15].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_16 : [16,17].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_18 : [18,19].all (byH data52 base50 2) = true := by decide +kernel
theorem pair52_20 : [20,21].all (byH data52 base50 2) = true := by decide +kernel
theorem cells52 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data52 base50 2) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair52_0) pair52_2) pair52_4) pair52_6) pair52_8) pair52_10) pair52_12) pair52_14) pair52_16) pair52_18) pair52_20
theorem rawSource52 : source data52 base50 2 :=
  bindSource (by decide +kernel) cells52
#print axioms rawSource52
end Joint104.Literal.ControlPack
