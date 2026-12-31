import Unified.Joint104.Transpose20

-- Upstream/Band21
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair21_0 : [0,1].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_2 : [2,3].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_4 : [4,5].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_6 : [6,7].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_8 : [8,9].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_10 : [10,11].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_12 : [12,13].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_14 : [14,15].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_16 : [16,17].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_18 : [18,19].all (byH data21 base20 1) = true := by decide +kernel
theorem pair21_20 : [20,21].all (byH data21 base20 1) = true := by decide +kernel
theorem rawSource21 : source data21 base20 1 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data21 base20 1) = true
  simp only [List.all_append,pair21_0,pair21_2,pair21_4,pair21_6,pair21_8,pair21_10,pair21_12,pair21_14,pair21_16,pair21_18,pair21_20,Bool.and_self]
#print axioms rawSource21
end Joint104.Literal.ControlPack
