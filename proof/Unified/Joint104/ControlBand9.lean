import Unified.Joint104.Transpose5

-- Upstream/Band9
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair9_0 : [0,1].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_2 : [2,3].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_4 : [4,5].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_6 : [6,7].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_8 : [8,9].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_10 : [10,11].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_12 : [12,13].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_14 : [14,15].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_16 : [16,17].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_18 : [18,19].all (byH data9 base5 4) = true := by decide +kernel
theorem pair9_20 : [20,21].all (byH data9 base5 4) = true := by decide +kernel
theorem rawSource9 : source data9 base5 4 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data9 base5 4) = true
  simp only [List.all_append,pair9_0,pair9_2,pair9_4,pair9_6,pair9_8,pair9_10,pair9_12,pair9_14,pair9_16,pair9_18,pair9_20,Bool.and_self]
#print axioms rawSource9
end Joint104.Literal.ControlPack
