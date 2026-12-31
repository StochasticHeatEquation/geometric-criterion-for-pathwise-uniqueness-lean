import Unified.Joint104.Transpose45

-- Upstream/Band45
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair45_0 : [0,1].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_2 : [2,3].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_4 : [4,5].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_6 : [6,7].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_8 : [8,9].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_10 : [10,11].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_12 : [12,13].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_14 : [14,15].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_16 : [16,17].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_18 : [18,19].all (byH data45 base45 0) = true := by decide +kernel
theorem pair45_20 : [20,21].all (byH data45 base45 0) = true := by decide +kernel
theorem cells45 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data45 base45 0) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair45_0) pair45_2) pair45_4) pair45_6) pair45_8) pair45_10) pair45_12) pair45_14) pair45_16) pair45_18) pair45_20
theorem rawSource45 : source data45 base45 0 :=
  bindSource (by decide +kernel) cells45
#print axioms rawSource45
end Joint104.Literal.ControlPack
