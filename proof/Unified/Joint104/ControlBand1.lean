import Unified.Joint104.Transpose0

-- Upstream/Band1
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair1_0 : [0,1].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_2 : [2,3].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_4 : [4,5].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_6 : [6,7].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_8 : [8,9].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_10 : [10,11].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_12 : [12,13].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_14 : [14,15].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_16 : [16,17].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_18 : [18,19].all (byH data1 base0 1) = true := by decide +kernel
theorem pair1_20 : [20,21].all (byH data1 base0 1) = true := by decide +kernel
theorem rawSource1 : source data1 base0 1 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data1 base0 1) = true
  simp only [List.all_append,pair1_0,pair1_2,pair1_4,pair1_6,pair1_8,pair1_10,pair1_12,pair1_14,pair1_16,pair1_18,pair1_20,Bool.and_self]
#print axioms rawSource1
end Joint104.Literal.ControlPack
