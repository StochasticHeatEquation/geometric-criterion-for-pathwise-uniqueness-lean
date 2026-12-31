import Unified.Joint104.Transpose5

-- Upstream/Band7
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair7_0 : [0,1].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_2 : [2,3].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_4 : [4,5].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_6 : [6,7].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_8 : [8,9].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_10 : [10,11].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_12 : [12,13].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_14 : [14,15].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_16 : [16,17].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_18 : [18,19].all (byH data7 base5 2) = true := by decide +kernel
theorem pair7_20 : [20,21].all (byH data7 base5 2) = true := by decide +kernel
theorem rawSource7 : source data7 base5 2 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data7 base5 2) = true
  simp only [List.all_append,pair7_0,pair7_2,pair7_4,pair7_6,pair7_8,pair7_10,pair7_12,pair7_14,pair7_16,pair7_18,pair7_20,Bool.and_self]
#print axioms rawSource7
end Joint104.Literal.ControlPack
