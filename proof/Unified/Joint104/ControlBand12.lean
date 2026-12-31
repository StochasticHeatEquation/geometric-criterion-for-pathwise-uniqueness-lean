import Unified.Joint104.Transpose10

-- Upstream/Band12
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair12_0 : [0,1].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_2 : [2,3].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_4 : [4,5].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_6 : [6,7].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_8 : [8,9].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_10 : [10,11].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_12 : [12,13].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_14 : [14,15].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_16 : [16,17].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_18 : [18,19].all (byH data12 base10 2) = true := by decide +kernel
theorem pair12_20 : [20,21].all (byH data12 base10 2) = true := by decide +kernel
theorem rawSource12 : source data12 base10 2 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data12 base10 2) = true
  simp only [List.all_append,pair12_0,pair12_2,pair12_4,pair12_6,pair12_8,pair12_10,pair12_12,pair12_14,pair12_16,pair12_18,pair12_20,Bool.and_self]
#print axioms rawSource12
end Joint104.Literal.ControlPack
