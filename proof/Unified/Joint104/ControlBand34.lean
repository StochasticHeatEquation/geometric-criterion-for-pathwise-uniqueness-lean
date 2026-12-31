import Unified.Joint104.Transpose30

-- Upstream/Band34
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair34_0 : [0,1].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_2 : [2,3].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_4 : [4,5].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_6 : [6,7].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_8 : [8,9].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_10 : [10,11].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_12 : [12,13].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_14 : [14,15].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_16 : [16,17].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_18 : [18,19].all (byH data34 base30 4) = true := by decide +kernel
theorem pair34_20 : [20,21].all (byH data34 base30 4) = true := by decide +kernel
theorem cells34 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data34 base30 4) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair34_0) pair34_2) pair34_4) pair34_6) pair34_8) pair34_10) pair34_12) pair34_14) pair34_16) pair34_18) pair34_20
theorem rawSource34 : source data34 base30 4 :=
  bindSource (by decide +kernel) cells34
#print axioms rawSource34
end Joint104.Literal.ControlPack
