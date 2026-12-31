import Unified.Joint104.Transpose45

-- Upstream/Band46
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair46_0 : [0,1].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_2 : [2,3].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_4 : [4,5].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_6 : [6,7].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_8 : [8,9].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_10 : [10,11].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_12 : [12,13].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_14 : [14,15].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_16 : [16,17].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_18 : [18,19].all (byH data46 base45 1) = true := by decide +kernel
theorem pair46_20 : [20,21].all (byH data46 base45 1) = true := by decide +kernel
theorem cells46 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data46 base45 1) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair46_0) pair46_2) pair46_4) pair46_6) pair46_8) pair46_10) pair46_12) pair46_14) pair46_16) pair46_18) pair46_20
theorem rawSource46 : source data46 base45 1 :=
  bindSource (by decide +kernel) cells46
#print axioms rawSource46
end Joint104.Literal.ControlPack
