import Unified.Joint104.Transpose10

-- Upstream/Band13
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair13_0 : [0,1].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_2 : [2,3].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_4 : [4,5].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_6 : [6,7].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_8 : [8,9].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_10 : [10,11].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_12 : [12,13].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_14 : [14,15].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_16 : [16,17].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_18 : [18,19].all (byH data13 base10 3) = true := by decide +kernel
theorem pair13_20 : [20,21].all (byH data13 base10 3) = true := by decide +kernel
theorem rawSource13 : source data13 base10 3 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data13 base10 3) = true
  simp only [List.all_append,pair13_0,pair13_2,pair13_4,pair13_6,pair13_8,pair13_10,pair13_12,pair13_14,pair13_16,pair13_18,pair13_20,Bool.and_self]
#print axioms rawSource13
end Joint104.Literal.ControlPack
