import Unified.Joint104.Transpose20

-- Upstream/Band20
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair20_0 : [0,1].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_2 : [2,3].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_4 : [4,5].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_6 : [6,7].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_8 : [8,9].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_10 : [10,11].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_12 : [12,13].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_14 : [14,15].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_16 : [16,17].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_18 : [18,19].all (byH data20 base20 0) = true := by decide +kernel
theorem pair20_20 : [20,21].all (byH data20 base20 0) = true := by decide +kernel
theorem rawSource20 : source data20 base20 0 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data20 base20 0) = true
  simp only [List.all_append,pair20_0,pair20_2,pair20_4,pair20_6,pair20_8,pair20_10,pair20_12,pair20_14,pair20_16,pair20_18,pair20_20,Bool.and_self]
#print axioms rawSource20
end Joint104.Literal.ControlPack
