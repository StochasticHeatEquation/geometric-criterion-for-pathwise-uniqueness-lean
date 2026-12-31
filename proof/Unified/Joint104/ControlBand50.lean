import Unified.Joint104.Transpose50

-- Upstream/Band50
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair50_0 : [0,1].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_2 : [2,3].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_4 : [4,5].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_6 : [6,7].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_8 : [8,9].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_10 : [10,11].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_12 : [12,13].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_14 : [14,15].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_16 : [16,17].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_18 : [18,19].all (byH data50 base50 0) = true := by decide +kernel
theorem pair50_20 : [20,21].all (byH data50 base50 0) = true := by decide +kernel
theorem cells50 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data50 base50 0) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair50_0) pair50_2) pair50_4) pair50_6) pair50_8) pair50_10) pair50_12) pair50_14) pair50_16) pair50_18) pair50_20
theorem rawSource50 : source data50 base50 0 :=
  bindSource (by decide +kernel) cells50
#print axioms rawSource50
end Joint104.Literal.ControlPack
