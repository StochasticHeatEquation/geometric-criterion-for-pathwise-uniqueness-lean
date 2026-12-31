import Unified.Joint104.Transpose35

-- Upstream/Band36
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair36_0 : [0,1].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_2 : [2,3].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_4 : [4,5].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_6 : [6,7].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_8 : [8,9].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_10 : [10,11].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_12 : [12,13].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_14 : [14,15].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_16 : [16,17].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_18 : [18,19].all (byH data36 base35 1) = true := by decide +kernel
theorem pair36_20 : [20,21].all (byH data36 base35 1) = true := by decide +kernel
theorem cells36 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data36 base35 1) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair36_0) pair36_2) pair36_4) pair36_6) pair36_8) pair36_10) pair36_12) pair36_14) pair36_16) pair36_18) pair36_20
theorem rawSource36 : source data36 base35 1 :=
  bindSource (by decide +kernel) cells36
#print axioms rawSource36
end Joint104.Literal.ControlPack
