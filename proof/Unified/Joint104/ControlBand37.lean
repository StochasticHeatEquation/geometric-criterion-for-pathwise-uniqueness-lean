import Unified.Joint104.Transpose35

-- Upstream/Band37
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair37_0 : [0,1].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_2 : [2,3].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_4 : [4,5].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_6 : [6,7].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_8 : [8,9].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_10 : [10,11].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_12 : [12,13].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_14 : [14,15].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_16 : [16,17].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_18 : [18,19].all (byH data37 base35 2) = true := by decide +kernel
theorem pair37_20 : [20,21].all (byH data37 base35 2) = true := by decide +kernel
theorem cells37 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data37 base35 2) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair37_0) pair37_2) pair37_4) pair37_6) pair37_8) pair37_10) pair37_12) pair37_14) pair37_16) pair37_18) pair37_20
theorem rawSource37 : source data37 base35 2 :=
  bindSource (by decide +kernel) cells37
#print axioms rawSource37
end Joint104.Literal.ControlPack
