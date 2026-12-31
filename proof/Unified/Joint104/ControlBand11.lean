import Unified.Joint104.Transpose10

-- Upstream/Band11
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair11_0 : [0,1].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_2 : [2,3].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_4 : [4,5].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_6 : [6,7].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_8 : [8,9].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_10 : [10,11].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_12 : [12,13].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_14 : [14,15].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_16 : [16,17].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_18 : [18,19].all (byH data11 base10 1) = true := by decide +kernel
theorem pair11_20 : [20,21].all (byH data11 base10 1) = true := by decide +kernel
theorem rawSource11 : source data11 base10 1 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data11 base10 1) = true
  simp only [List.all_append,pair11_0,pair11_2,pair11_4,pair11_6,pair11_8,pair11_10,pair11_12,pair11_14,pair11_16,pair11_18,pair11_20,Bool.and_self]
#print axioms rawSource11
end Joint104.Literal.ControlPack
