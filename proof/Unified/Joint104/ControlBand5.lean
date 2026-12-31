import Unified.Joint104.Transpose5

-- Upstream/Band5
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pair5_0 : [0,1].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_2 : [2,3].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_4 : [4,5].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_6 : [6,7].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_8 : [8,9].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_10 : [10,11].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_12 : [12,13].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_14 : [14,15].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_16 : [16,17].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_18 : [18,19].all (byH data5 base5 0) = true := by decide +kernel
theorem pair5_20 : [20,21].all (byH data5 base5 0) = true := by decide +kernel
theorem rawSource5 : source data5 base5 0 := by
  apply joinSource
  change ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data5 base5 0) = true
  simp only [List.all_append,pair5_0,pair5_2,pair5_4,pair5_6,pair5_8,pair5_10,pair5_12,pair5_14,pair5_16,pair5_18,pair5_20,Bool.and_self]
#print axioms rawSource5
end Joint104.Literal.ControlPack
