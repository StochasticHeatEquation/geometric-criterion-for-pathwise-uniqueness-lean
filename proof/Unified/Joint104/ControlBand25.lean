import Unified.Joint104.Transpose25

-- Upstream/Band25
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair25_0 : [0,1].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_2 : [2,3].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_4 : [4,5].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_6 : [6,7].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_8 : [8,9].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_10 : [10,11].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_12 : [12,13].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_14 : [14,15].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_16 : [16,17].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_18 : [18,19].all (byH data25 base25 0) = true := by decide +kernel
theorem pair25_20 : [20,21].all (byH data25 base25 0) = true := by decide +kernel
theorem cells25 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data25 base25 0) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair25_0) pair25_2) pair25_4) pair25_6) pair25_8) pair25_10) pair25_12) pair25_14) pair25_16) pair25_18) pair25_20
theorem rawSource25 : source data25 base25 0 :=
  bindSource (by decide +kernel) cells25
#print axioms rawSource25
end Joint104.Literal.ControlPack
