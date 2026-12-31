import Unified.Joint104.Transpose45

-- Upstream/Band48
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair48_0 : [0,1].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_2 : [2,3].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_4 : [4,5].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_6 : [6,7].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_8 : [8,9].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_10 : [10,11].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_12 : [12,13].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_14 : [14,15].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_16 : [16,17].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_18 : [18,19].all (byH data48 base45 3) = true := by decide +kernel
theorem pair48_20 : [20,21].all (byH data48 base45 3) = true := by decide +kernel
theorem cells48 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data48 base45 3) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair48_0) pair48_2) pair48_4) pair48_6) pair48_8) pair48_10) pair48_12) pair48_14) pair48_16) pair48_18) pair48_20
theorem rawSource48 : source data48 base45 3 :=
  bindSource (by decide +kernel) cells48
#print axioms rawSource48
end Joint104.Literal.ControlPack
