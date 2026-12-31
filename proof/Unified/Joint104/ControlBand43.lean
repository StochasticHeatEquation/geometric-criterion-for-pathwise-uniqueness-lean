import Unified.Joint104.Transpose40

-- Upstream/Band43
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair43_0 : [0,1].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_2 : [2,3].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_4 : [4,5].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_6 : [6,7].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_8 : [8,9].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_10 : [10,11].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_12 : [12,13].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_14 : [14,15].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_16 : [16,17].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_18 : [18,19].all (byH data43 base40 3) = true := by decide +kernel
theorem pair43_20 : [20,21].all (byH data43 base40 3) = true := by decide +kernel
theorem cells43 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data43 base40 3) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair43_0) pair43_2) pair43_4) pair43_6) pair43_8) pair43_10) pair43_12) pair43_14) pair43_16) pair43_18) pair43_20
theorem rawSource43 : source data43 base40 3 :=
  bindSource (by decide +kernel) cells43
#print axioms rawSource43
end Joint104.Literal.ControlPack
