import Unified.Joint104.Transpose35

-- Upstream/Band35
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair35_0 : [0,1].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_2 : [2,3].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_4 : [4,5].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_6 : [6,7].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_8 : [8,9].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_10 : [10,11].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_12 : [12,13].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_14 : [14,15].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_16 : [16,17].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_18 : [18,19].all (byH data35 base35 0) = true := by decide +kernel
theorem pair35_20 : [20,21].all (byH data35 base35 0) = true := by decide +kernel
theorem cells35 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data35 base35 0) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair35_0) pair35_2) pair35_4) pair35_6) pair35_8) pair35_10) pair35_12) pair35_14) pair35_16) pair35_18) pair35_20
theorem rawSource35 : source data35 base35 0 :=
  bindSource (by decide +kernel) cells35
#print axioms rawSource35
end Joint104.Literal.ControlPack
