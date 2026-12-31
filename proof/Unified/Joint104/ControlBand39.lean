import Unified.Joint104.Transpose35

-- Upstream/Band39
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair39_0 : [0,1].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_2 : [2,3].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_4 : [4,5].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_6 : [6,7].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_8 : [8,9].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_10 : [10,11].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_12 : [12,13].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_14 : [14,15].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_16 : [16,17].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_18 : [18,19].all (byH data39 base35 4) = true := by decide +kernel
theorem pair39_20 : [20,21].all (byH data39 base35 4) = true := by decide +kernel
theorem cells39 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data39 base35 4) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair39_0) pair39_2) pair39_4) pair39_6) pair39_8) pair39_10) pair39_12) pair39_14) pair39_16) pair39_18) pair39_20
theorem rawSource39 : source data39 base35 4 :=
  bindSource (by decide +kernel) cells39
#print axioms rawSource39
end Joint104.Literal.ControlPack
