import Unified.Joint104.Transpose30

-- Upstream/Band31
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair31_0 : [0,1].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_2 : [2,3].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_4 : [4,5].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_6 : [6,7].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_8 : [8,9].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_10 : [10,11].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_12 : [12,13].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_14 : [14,15].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_16 : [16,17].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_18 : [18,19].all (byH data31 base30 1) = true := by decide +kernel
theorem pair31_20 : [20,21].all (byH data31 base30 1) = true := by decide +kernel
theorem cells31 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data31 base30 1) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair31_0) pair31_2) pair31_4) pair31_6) pair31_8) pair31_10) pair31_12) pair31_14) pair31_16) pair31_18) pair31_20
theorem rawSource31 : source data31 base30 1 :=
  bindSource (by decide +kernel) cells31
#print axioms rawSource31
end Joint104.Literal.ControlPack
