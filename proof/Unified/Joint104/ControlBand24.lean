import Unified.Joint104.Transpose20

-- Upstream/Band24
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair24_0 : [0,1].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_2 : [2,3].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_4 : [4,5].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_6 : [6,7].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_8 : [8,9].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_10 : [10,11].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_12 : [12,13].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_14 : [14,15].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_16 : [16,17].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_18 : [18,19].all (byH data24 base20 4) = true := by decide +kernel
theorem pair24_20 : [20,21].all (byH data24 base20 4) = true := by decide +kernel
theorem cells24 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data24 base20 4) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair24_0) pair24_2) pair24_4) pair24_6) pair24_8) pair24_10) pair24_12) pair24_14) pair24_16) pair24_18) pair24_20
theorem rawSource24 : source data24 base20 4 :=
  bindSource (by decide +kernel) cells24
#print axioms rawSource24
end Joint104.Literal.ControlPack
