import Unified.Joint104.Transpose45

-- Upstream/Band47
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair47_0 : [0,1].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_2 : [2,3].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_4 : [4,5].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_6 : [6,7].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_8 : [8,9].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_10 : [10,11].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_12 : [12,13].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_14 : [14,15].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_16 : [16,17].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_18 : [18,19].all (byH data47 base45 2) = true := by decide +kernel
theorem pair47_20 : [20,21].all (byH data47 base45 2) = true := by decide +kernel
theorem cells47 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data47 base45 2) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair47_0) pair47_2) pair47_4) pair47_6) pair47_8) pair47_10) pair47_12) pair47_14) pair47_16) pair47_18) pair47_20
theorem rawSource47 : source data47 base45 2 :=
  bindSource (by decide +kernel) cells47
#print axioms rawSource47
end Joint104.Literal.ControlPack
