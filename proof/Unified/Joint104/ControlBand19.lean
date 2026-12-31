import Unified.Joint104.Transpose15

-- Upstream/Band19
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair19_0 : [0,1].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_2 : [2,3].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_4 : [4,5].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_6 : [6,7].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_8 : [8,9].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_10 : [10,11].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_12 : [12,13].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_14 : [14,15].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_16 : [16,17].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_18 : [18,19].all (byH data19 base15 4) = true := by decide +kernel
theorem pair19_20 : [20,21].all (byH data19 base15 4) = true := by decide +kernel
theorem cells19 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data19 base15 4) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair19_0) pair19_2) pair19_4) pair19_6) pair19_8) pair19_10) pair19_12) pair19_14) pair19_16) pair19_18) pair19_20
theorem rawSource19 : source data19 base15 4 :=
  bindSource (by decide +kernel) cells19
#print axioms rawSource19
end Joint104.Literal.ControlPack
