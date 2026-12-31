import Unified.Joint104.Transpose50

-- Upstream/Band53
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair53_0 : [0,1].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_2 : [2,3].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_4 : [4,5].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_6 : [6,7].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_8 : [8,9].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_10 : [10,11].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_12 : [12,13].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_14 : [14,15].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_16 : [16,17].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_18 : [18,19].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem pair53_20 : [20,21].all (byH data53 base50 3) = true := by rw [←restored53]; decide +kernel
theorem cells53 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data53 base50 3) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair53_0) pair53_2) pair53_4) pair53_6) pair53_8) pair53_10) pair53_12) pair53_14) pair53_16) pair53_18) pair53_20
theorem rawSource53 : source data53 base50 3 :=
  bindSource (by decide +kernel) cells53
#print axioms rawSource53
end Joint104.Literal.ControlPack
