import Unified.Joint104.Transpose15

-- Upstream/Band18
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair18_0 : [0,1].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_2 : [2,3].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_4 : [4,5].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_6 : [6,7].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_8 : [8,9].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_10 : [10,11].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_12 : [12,13].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_14 : [14,15].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_16 : [16,17].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_18 : [18,19].all (byH data18 base15 3) = true := by decide +kernel
theorem pair18_20 : [20,21].all (byH data18 base15 3) = true := by decide +kernel
theorem rawSource18 : source data18 base15 3 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data18 base15 3) = true
  simp only [List.all_append,pair18_0,pair18_2,pair18_4,pair18_6,pair18_8,pair18_10,pair18_12,pair18_14,pair18_16,pair18_18,pair18_20,Bool.and_self]
#print axioms rawSource18
end Joint104.Literal.ControlPack
