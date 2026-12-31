import Unified.Joint104.Transpose45

-- Upstream/Band49
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair49_0 : [0,1].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_2 : [2,3].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_4 : [4,5].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_6 : [6,7].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_8 : [8,9].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_10 : [10,11].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_12 : [12,13].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_14 : [14,15].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_16 : [16,17].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_18 : [18,19].all (byH data49 base45 4) = true := by decide +kernel
theorem pair49_20 : [20,21].all (byH data49 base45 4) = true := by decide +kernel
theorem cells49 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data49 base45 4) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair49_0) pair49_2) pair49_4) pair49_6) pair49_8) pair49_10) pair49_12) pair49_14) pair49_16) pair49_18) pair49_20
theorem rawSource49 : source data49 base45 4 :=
  bindSource (by decide +kernel) cells49
#print axioms rawSource49
end Joint104.Literal.ControlPack
