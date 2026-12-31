import Unified.Joint104.Transpose25

-- Upstream/Band28
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair28_0 : [0,1].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_2 : [2,3].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_4 : [4,5].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_6 : [6,7].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_8 : [8,9].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_10 : [10,11].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_12 : [12,13].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_14 : [14,15].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_16 : [16,17].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_18 : [18,19].all (byH data28 base25 3) = true := by decide +kernel
theorem pair28_20 : [20,21].all (byH data28 base25 3) = true := by decide +kernel
theorem cells28 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data28 base25 3) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair28_0) pair28_2) pair28_4) pair28_6) pair28_8) pair28_10) pair28_12) pair28_14) pair28_16) pair28_18) pair28_20
theorem rawSource28 : source data28 base25 3 :=
  bindSource (by decide +kernel) cells28
#print axioms rawSource28
end Joint104.Literal.ControlPack
