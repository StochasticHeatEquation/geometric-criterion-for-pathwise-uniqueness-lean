import Unified.Joint104.Transpose30

-- Upstream/Band32
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair32_0 : [0,1].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_2 : [2,3].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_4 : [4,5].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_6 : [6,7].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_8 : [8,9].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_10 : [10,11].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_12 : [12,13].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_14 : [14,15].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_16 : [16,17].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_18 : [18,19].all (byH data32 base30 2) = true := by decide +kernel
theorem pair32_20 : [20,21].all (byH data32 base30 2) = true := by decide +kernel
theorem cells32 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data32 base30 2) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair32_0) pair32_2) pair32_4) pair32_6) pair32_8) pair32_10) pair32_12) pair32_14) pair32_16) pair32_18) pair32_20
theorem rawSource32 : source data32 base30 2 :=
  bindSource (by decide +kernel) cells32
#print axioms rawSource32
end Joint104.Literal.ControlPack
