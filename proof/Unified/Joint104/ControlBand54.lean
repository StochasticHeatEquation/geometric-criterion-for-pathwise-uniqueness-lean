import Unified.Joint104.Transpose50

-- Upstream/Band54
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair54_0 : [0,1].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_2 : [2,3].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_4 : [4,5].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_6 : [6,7].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_8 : [8,9].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_10 : [10,11].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_12 : [12,13].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_14 : [14,15].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_16 : [16,17].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_18 : [18,19].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem pair54_20 : [20,21].all (byH data54 base50 4) = true := by rw [←restored54]; decide +kernel
theorem cells54 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data54 base50 4) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair54_0) pair54_2) pair54_4) pair54_6) pair54_8) pair54_10) pair54_12) pair54_14) pair54_16) pair54_18) pair54_20
theorem rawSource54 : source data54 base50 4 :=
  bindSource (by decide +kernel) cells54
#print axioms rawSource54
end Joint104.Literal.ControlPack
