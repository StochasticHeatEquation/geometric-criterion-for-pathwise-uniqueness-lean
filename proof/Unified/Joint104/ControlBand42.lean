import Unified.Joint104.Transpose40

-- Upstream/Band42
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair42_0 : [0,1].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_2 : [2,3].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_4 : [4,5].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_6 : [6,7].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_8 : [8,9].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_10 : [10,11].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_12 : [12,13].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_14 : [14,15].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_16 : [16,17].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_18 : [18,19].all (byH data42 base40 2) = true := by decide +kernel
theorem pair42_20 : [20,21].all (byH data42 base40 2) = true := by decide +kernel
theorem cells42 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data42 base40 2) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair42_0) pair42_2) pair42_4) pair42_6) pair42_8) pair42_10) pair42_12) pair42_14) pair42_16) pair42_18) pair42_20
theorem rawSource42 : source data42 base40 2 :=
  bindSource (by decide +kernel) cells42
#print axioms rawSource42
end Joint104.Literal.ControlPack
