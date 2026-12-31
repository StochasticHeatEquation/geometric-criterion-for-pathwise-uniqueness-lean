import Unified.Joint104.Transpose5

-- Upstream/Band6
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair6_0 : [0,1].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_2 : [2,3].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_4 : [4,5].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_6 : [6,7].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_8 : [8,9].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_10 : [10,11].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_12 : [12,13].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_14 : [14,15].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_16 : [16,17].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_18 : [18,19].all (byH data6 base5 1) = true := by decide +kernel
theorem pair6_20 : [20,21].all (byH data6 base5 1) = true := by decide +kernel
theorem rawSource6 : source data6 base5 1 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data6 base5 1) = true
  simp only [List.all_append,pair6_0,pair6_2,pair6_4,pair6_6,pair6_8,pair6_10,pair6_12,pair6_14,pair6_16,pair6_18,pair6_20,Bool.and_self]
#print axioms rawSource6
end Joint104.Literal.ControlPack
