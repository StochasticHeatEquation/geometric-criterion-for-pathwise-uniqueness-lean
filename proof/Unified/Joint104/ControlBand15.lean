import Unified.Joint104.Transpose15

-- Upstream/Band15
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair15_0 : [0,1].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_2 : [2,3].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_4 : [4,5].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_6 : [6,7].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_8 : [8,9].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_10 : [10,11].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_12 : [12,13].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_14 : [14,15].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_16 : [16,17].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_18 : [18,19].all (byH data15 base15 0) = true := by decide +kernel
theorem pair15_20 : [20,21].all (byH data15 base15 0) = true := by decide +kernel
theorem rawSource15 : source data15 base15 0 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data15 base15 0) = true
  simp only [List.all_append,pair15_0,pair15_2,pair15_4,pair15_6,pair15_8,pair15_10,pair15_12,pair15_14,pair15_16,pair15_18,pair15_20,Bool.and_self]
#print axioms rawSource15
end Joint104.Literal.ControlPack
