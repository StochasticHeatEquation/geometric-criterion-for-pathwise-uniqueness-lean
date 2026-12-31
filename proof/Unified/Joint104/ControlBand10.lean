import Unified.Joint104.Transpose10

-- Upstream/Band10
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair10_0 : [0,1].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_2 : [2,3].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_4 : [4,5].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_6 : [6,7].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_8 : [8,9].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_10 : [10,11].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_12 : [12,13].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_14 : [14,15].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_16 : [16,17].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_18 : [18,19].all (byH data10 base10 0) = true := by decide +kernel
theorem pair10_20 : [20,21].all (byH data10 base10 0) = true := by decide +kernel
theorem rawSource10 : source data10 base10 0 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data10 base10 0) = true
  simp only [List.all_append,pair10_0,pair10_2,pair10_4,pair10_6,pair10_8,pair10_10,pair10_12,pair10_14,pair10_16,pair10_18,pair10_20,Bool.and_self]
#print axioms rawSource10
end Joint104.Literal.ControlPack
