import Unified.Joint104.Transpose25

-- Upstream/Band27
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair27_0 : [0,1].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_2 : [2,3].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_4 : [4,5].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_6 : [6,7].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_8 : [8,9].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_10 : [10,11].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_12 : [12,13].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_14 : [14,15].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_16 : [16,17].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_18 : [18,19].all (byH data27 base25 2) = true := by decide +kernel
theorem pair27_20 : [20,21].all (byH data27 base25 2) = true := by decide +kernel
theorem cells27 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data27 base25 2) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair27_0) pair27_2) pair27_4) pair27_6) pair27_8) pair27_10) pair27_12) pair27_14) pair27_16) pair27_18) pair27_20
theorem rawSource27 : source data27 base25 2 :=
  bindSource (by decide +kernel) cells27
#print axioms rawSource27
end Joint104.Literal.ControlPack
