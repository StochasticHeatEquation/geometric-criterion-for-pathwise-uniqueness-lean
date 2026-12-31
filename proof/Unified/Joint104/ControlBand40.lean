import Unified.Joint104.Transpose40

-- Upstream/Band40
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair40_0 : [0,1].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_2 : [2,3].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_4 : [4,5].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_6 : [6,7].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_8 : [8,9].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_10 : [10,11].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_12 : [12,13].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_14 : [14,15].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_16 : [16,17].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_18 : [18,19].all (byH data40 base40 0) = true := by decide +kernel
theorem pair40_20 : [20,21].all (byH data40 base40 0) = true := by decide +kernel
theorem cells40 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data40 base40 0) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair40_0) pair40_2) pair40_4) pair40_6) pair40_8) pair40_10) pair40_12) pair40_14) pair40_16) pair40_18) pair40_20
theorem rawSource40 : source data40 base40 0 :=
  bindSource (by decide +kernel) cells40
#print axioms rawSource40
end Joint104.Literal.ControlPack
