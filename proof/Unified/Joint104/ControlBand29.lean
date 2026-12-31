import Unified.Joint104.Transpose25

-- Upstream/Band29
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair29_0 : [0,1].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_2 : [2,3].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_4 : [4,5].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_6 : [6,7].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_8 : [8,9].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_10 : [10,11].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_12 : [12,13].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_14 : [14,15].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_16 : [16,17].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_18 : [18,19].all (byH data29 base25 4) = true := by decide +kernel
theorem pair29_20 : [20,21].all (byH data29 base25 4) = true := by decide +kernel
theorem cells29 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data29 base25 4) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair29_0) pair29_2) pair29_4) pair29_6) pair29_8) pair29_10) pair29_12) pair29_14) pair29_16) pair29_18) pair29_20
theorem rawSource29 : source data29 base25 4 :=
  bindSource (by decide +kernel) cells29
#print axioms rawSource29
end Joint104.Literal.ControlPack
