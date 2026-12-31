import Unified.Joint104.Transpose5

-- Upstream/Band8
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair8_0 : [0,1].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_2 : [2,3].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_4 : [4,5].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_6 : [6,7].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_8 : [8,9].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_10 : [10,11].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_12 : [12,13].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_14 : [14,15].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_16 : [16,17].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_18 : [18,19].all (byH data8 base5 3) = true := by decide +kernel
theorem pair8_20 : [20,21].all (byH data8 base5 3) = true := by decide +kernel
theorem rawSource8 : source data8 base5 3 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data8 base5 3) = true
  simp only [List.all_append,pair8_0,pair8_2,pair8_4,pair8_6,pair8_8,pair8_10,pair8_12,pair8_14,pair8_16,pair8_18,pair8_20,Bool.and_self]
#print axioms rawSource8
end Joint104.Literal.ControlPack
