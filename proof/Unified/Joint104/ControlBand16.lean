import Unified.Joint104.Transpose15

-- Upstream/Band16
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair16_0 : [0,1].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_2 : [2,3].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_4 : [4,5].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_6 : [6,7].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_8 : [8,9].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_10 : [10,11].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_12 : [12,13].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_14 : [14,15].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_16 : [16,17].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_18 : [18,19].all (byH data16 base15 1) = true := by decide +kernel
theorem pair16_20 : [20,21].all (byH data16 base15 1) = true := by decide +kernel
theorem rawSource16 : source data16 base15 1 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data16 base15 1) = true
  simp only [List.all_append,pair16_0,pair16_2,pair16_4,pair16_6,pair16_8,pair16_10,pair16_12,pair16_14,pair16_16,pair16_18,pair16_20,Bool.and_self]
#print axioms rawSource16
end Joint104.Literal.ControlPack
