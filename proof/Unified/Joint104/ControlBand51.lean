import Unified.Joint104.Transpose50

-- Upstream/Band51
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair51_0 : [0,1].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_2 : [2,3].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_4 : [4,5].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_6 : [6,7].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_8 : [8,9].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_10 : [10,11].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_12 : [12,13].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_14 : [14,15].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_16 : [16,17].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_18 : [18,19].all (byH data51 base50 1) = true := by decide +kernel
theorem pair51_20 : [20,21].all (byH data51 base50 1) = true := by decide +kernel
theorem cells51 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data51 base50 1) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair51_0) pair51_2) pair51_4) pair51_6) pair51_8) pair51_10) pair51_12) pair51_14) pair51_16) pair51_18) pair51_20
theorem rawSource51 : source data51 base50 1 :=
  bindSource (by decide +kernel) cells51
#print axioms rawSource51
end Joint104.Literal.ControlPack
