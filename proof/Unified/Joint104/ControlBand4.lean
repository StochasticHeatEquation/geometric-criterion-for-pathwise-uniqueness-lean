import Unified.Joint104.Transpose0

-- Upstream/Band4
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair4_0 : [0,1].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_2 : [2,3].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_4 : [4,5].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_6 : [6,7].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_8 : [8,9].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_10 : [10,11].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_12 : [12,13].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_14 : [14,15].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_16 : [16,17].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_18 : [18,19].all (byH data4 base0 4) = true := by decide +kernel
theorem pair4_20 : [20,21].all (byH data4 base0 4) = true := by decide +kernel
theorem rawSource4 : source data4 base0 4 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data4 base0 4) = true
  simp only [List.all_append,pair4_0,pair4_2,pair4_4,pair4_6,pair4_8,pair4_10,pair4_12,pair4_14,pair4_16,pair4_18,pair4_20,Bool.and_self]
#print axioms rawSource4
end Joint104.Literal.ControlPack
