import Unified.Joint104.Transpose30

-- Upstream/Band30
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair30_0 : [0,1].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_2 : [2,3].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_4 : [4,5].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_6 : [6,7].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_8 : [8,9].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_10 : [10,11].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_12 : [12,13].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_14 : [14,15].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_16 : [16,17].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_18 : [18,19].all (byH data30 base30 0) = true := by decide +kernel
theorem pair30_20 : [20,21].all (byH data30 base30 0) = true := by decide +kernel
theorem cells30 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data30 base30 0) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair30_0) pair30_2) pair30_4) pair30_6) pair30_8) pair30_10) pair30_12) pair30_14) pair30_16) pair30_18) pair30_20
theorem rawSource30 : source data30 base30 0 :=
  bindSource (by decide +kernel) cells30
#print axioms rawSource30
end Joint104.Literal.ControlPack
