import Unified.Joint104.Transpose40

-- Upstream/Band44
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair44_0 : [0,1].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_2 : [2,3].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_4 : [4,5].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_6 : [6,7].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_8 : [8,9].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_10 : [10,11].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_12 : [12,13].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_14 : [14,15].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_16 : [16,17].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_18 : [18,19].all (byH data44 base40 4) = true := by decide +kernel
theorem pair44_20 : [20,21].all (byH data44 base40 4) = true := by decide +kernel
theorem cells44 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data44 base40 4) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair44_0) pair44_2) pair44_4) pair44_6) pair44_8) pair44_10) pair44_12) pair44_14) pair44_16) pair44_18) pair44_20
theorem rawSource44 : source data44 base40 4 :=
  bindSource (by decide +kernel) cells44
#print axioms rawSource44
end Joint104.Literal.ControlPack
