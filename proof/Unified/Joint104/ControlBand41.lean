import Unified.Joint104.Transpose40

-- Upstream/Band41
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair41_0 : [0,1].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_2 : [2,3].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_4 : [4,5].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_6 : [6,7].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_8 : [8,9].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_10 : [10,11].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_12 : [12,13].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_14 : [14,15].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_16 : [16,17].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_18 : [18,19].all (byH data41 base40 1) = true := by decide +kernel
theorem pair41_20 : [20,21].all (byH data41 base40 1) = true := by decide +kernel
theorem cells41 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data41 base40 1) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair41_0) pair41_2) pair41_4) pair41_6) pair41_8) pair41_10) pair41_12) pair41_14) pair41_16) pair41_18) pair41_20
theorem rawSource41 : source data41 base40 1 :=
  bindSource (by decide +kernel) cells41
#print axioms rawSource41
end Joint104.Literal.ControlPack
