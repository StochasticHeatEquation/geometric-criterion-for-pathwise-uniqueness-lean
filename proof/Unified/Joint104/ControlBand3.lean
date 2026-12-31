import Unified.Joint104.Transpose0

-- Upstream/Band3
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair3_0 : [0,1].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_2 : [2,3].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_4 : [4,5].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_6 : [6,7].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_8 : [8,9].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_10 : [10,11].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_12 : [12,13].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_14 : [14,15].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_16 : [16,17].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_18 : [18,19].all (byH data3 base0 3) = true := by decide +kernel
theorem pair3_20 : [20,21].all (byH data3 base0 3) = true := by decide +kernel
theorem rawSource3 : source data3 base0 3 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data3 base0 3) = true
  simp only [List.all_append,pair3_0,pair3_2,pair3_4,pair3_6,pair3_8,pair3_10,pair3_12,pair3_14,pair3_16,pair3_18,pair3_20,Bool.and_self]
#print axioms rawSource3
end Joint104.Literal.ControlPack
