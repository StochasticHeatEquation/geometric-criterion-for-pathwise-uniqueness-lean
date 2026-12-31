import Unified.Joint104.Transpose20

-- Upstream/Band22
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair22_0 : [0,1].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_2 : [2,3].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_4 : [4,5].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_6 : [6,7].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_8 : [8,9].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_10 : [10,11].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_12 : [12,13].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_14 : [14,15].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_16 : [16,17].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_18 : [18,19].all (byH data22 base20 2) = true := by decide +kernel
theorem pair22_20 : [20,21].all (byH data22 base20 2) = true := by decide +kernel
theorem rawSource22 : source data22 base20 2 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data22 base20 2) = true
  simp only [List.all_append,pair22_0,pair22_2,pair22_4,pair22_6,pair22_8,pair22_10,pair22_12,pair22_14,pair22_16,pair22_18,pair22_20,Bool.and_self]
#print axioms rawSource22
end Joint104.Literal.ControlPack
