import Unified.Joint104.Transpose30

-- Upstream/Band33
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair33_0 : [0,1].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_2 : [2,3].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_4 : [4,5].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_6 : [6,7].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_8 : [8,9].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_10 : [10,11].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_12 : [12,13].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_14 : [14,15].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_16 : [16,17].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_18 : [18,19].all (byH data33 base30 3) = true := by decide +kernel
theorem pair33_20 : [20,21].all (byH data33 base30 3) = true := by decide +kernel
theorem cells33 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data33 base30 3) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair33_0) pair33_2) pair33_4) pair33_6) pair33_8) pair33_10) pair33_12) pair33_14) pair33_16) pair33_18) pair33_20
theorem rawSource33 : source data33 base30 3 :=
  bindSource (by decide +kernel) cells33
#print axioms rawSource33
end Joint104.Literal.ControlPack
