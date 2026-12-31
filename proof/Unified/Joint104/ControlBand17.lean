import Unified.Joint104.Transpose15

-- Upstream/Band17
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair17_0 : [0,1].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_2 : [2,3].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_4 : [4,5].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_6 : [6,7].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_8 : [8,9].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_10 : [10,11].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_12 : [12,13].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_14 : [14,15].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_16 : [16,17].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_18 : [18,19].all (byH data17 base15 2) = true := by decide +kernel
theorem pair17_20 : [20,21].all (byH data17 base15 2) = true := by decide +kernel
theorem rawSource17 : source data17 base15 2 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data17 base15 2) = true
  simp only [List.all_append,pair17_0,pair17_2,pair17_4,pair17_6,pair17_8,pair17_10,pair17_12,pair17_14,pair17_16,pair17_18,pair17_20,Bool.and_self]
#print axioms rawSource17
end Joint104.Literal.ControlPack
