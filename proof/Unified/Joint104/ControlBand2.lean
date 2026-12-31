import Unified.Joint104.Transpose0

-- Upstream/Band2
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair2_0 : [0,1].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_2 : [2,3].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_4 : [4,5].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_6 : [6,7].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_8 : [8,9].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_10 : [10,11].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_12 : [12,13].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_14 : [14,15].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_16 : [16,17].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_18 : [18,19].all (byH data2 base0 2) = true := by decide +kernel
theorem pair2_20 : [20,21].all (byH data2 base0 2) = true := by decide +kernel
theorem rawSource2 : source data2 base0 2 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data2 base0 2) = true
  simp only [List.all_append,pair2_0,pair2_2,pair2_4,pair2_6,pair2_8,pair2_10,pair2_12,pair2_14,pair2_16,pair2_18,pair2_20,Bool.and_self]
#print axioms rawSource2
end Joint104.Literal.ControlPack
