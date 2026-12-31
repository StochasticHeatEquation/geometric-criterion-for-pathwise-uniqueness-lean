import Unified.Joint104.Transpose25

-- Upstream/Band26
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair26_0 : [0,1].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_2 : [2,3].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_4 : [4,5].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_6 : [6,7].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_8 : [8,9].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_10 : [10,11].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_12 : [12,13].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_14 : [14,15].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_16 : [16,17].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_18 : [18,19].all (byH data26 base25 1) = true := by decide +kernel
theorem pair26_20 : [20,21].all (byH data26 base25 1) = true := by decide +kernel
theorem cells26 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data26 base25 1) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair26_0) pair26_2) pair26_4) pair26_6) pair26_8) pair26_10) pair26_12) pair26_14) pair26_16) pair26_18) pair26_20
theorem rawSource26 : source data26 base25 1 :=
  bindSource (by decide +kernel) cells26
#print axioms rawSource26
end Joint104.Literal.ControlPack
