import Unified.Joint104.Transpose10

-- Upstream/Band14
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair14_0 : [0,1].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_2 : [2,3].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_4 : [4,5].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_6 : [6,7].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_8 : [8,9].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_10 : [10,11].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_12 : [12,13].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_14 : [14,15].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_16 : [16,17].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_18 : [18,19].all (byH data14 base10 4) = true := by decide +kernel
theorem pair14_20 : [20,21].all (byH data14 base10 4) = true := by decide +kernel
theorem rawSource14 : source data14 base10 4 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data14 base10 4) = true
  simp only [List.all_append,pair14_0,pair14_2,pair14_4,pair14_6,pair14_8,pair14_10,pair14_12,pair14_14,pair14_16,pair14_18,pair14_20,Bool.and_self]
#print axioms rawSource14
end Joint104.Literal.ControlPack
