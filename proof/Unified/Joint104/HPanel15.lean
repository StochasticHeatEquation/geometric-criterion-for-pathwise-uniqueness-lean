import Unified.Joint104.HCheck15_0
import Unified.Joint104.HCheck15_1
import Unified.Joint104.HCheck15_2
import Unified.Joint104.HCheck15_3
import Unified.Joint104.HCheck15_4
import Unified.Joint104.HCheck15_5
import Unified.Joint104.HCheck15_6
import Unified.Joint104.HCheck15_7
import Unified.Joint104.HCheck15_8
import Unified.Joint104.HCheck15_9
import Unified.Joint104.HCheck15_10
import Unified.Joint104.HCheck15_11
import Unified.Joint104.HCheck15_12
import Unified.Joint104.HCheck15_13
import Unified.Joint104.HCheck15_14
import Unified.Joint104.HCheck15_15
import Unified.Joint104.HCheck15_16
import Unified.Joint104.HCheck15_17
import Unified.Joint104.HCheck15_18
import Unified.Joint104.HCheck15_19
import Unified.Joint104.HCheck15_20
import Unified.Joint104.HCheck15_21
import Unified.Joint104.Panel15

namespace Joint104.Literal.Block.TablePart15
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000
theorem origin (v k : Nat) (hv : v < 22) (hk : k < 507) :
    ShiftAt 15 v 1671525 boundW ((rows.drop (v*20)).take 20) k := by
  have h : v ∈ List.range 22 := List.mem_range.mpr hv
  have eq : List.range 22 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] := by decide +kernel
  rw [eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 k hk
  · exact h1 k hk
  · exact h2 k hk
  · exact h3 k hk
  · exact h4 k hk
  · exact h5 k hk
  · exact h6 k hk
  · exact h7 k hk
  · exact h8 k hk
  · exact h9 k hk
  · exact h10 k hk
  · exact h11 k hk
  · exact h12 k hk
  · exact h13 k hk
  · exact h14 k hk
  · exact h15 k hk
  · exact h16 k hk
  · exact h17 k hk
  · exact h18 k hk
  · exact h19 k hk
  · exact h20 k hk
  · exact h21 k hk
#print axioms origin
end Joint104.Literal.Block.TablePart15
