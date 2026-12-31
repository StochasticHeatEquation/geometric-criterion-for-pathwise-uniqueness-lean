import Unified.Joint104.Transpose0

-- Upstream/Band0
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair0_0 : [0,1].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_2 : [2,3].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_4 : [4,5].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_6 : [6,7].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_8 : [8,9].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_10 : [10,11].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_12 : [12,13].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_14 : [14,15].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_16 : [16,17].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_18 : [18,19].all (byH data0 base0 0) = true := by decide +kernel
theorem pair0_20 : [20,21].all (byH data0 base0 0) = true := by decide +kernel
theorem rawSource0 : source data0 base0 0 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data0 base0 0) = true
  simp only [List.all_append,pair0_0,pair0_2,pair0_4,pair0_6,pair0_8,pair0_10,pair0_12,pair0_14,pair0_16,pair0_18,pair0_20,Bool.and_self]
#print axioms rawSource0
end Joint104.Literal.ControlPack
