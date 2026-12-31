import Unified.Joint104.AllProducts
import Unified.Joint104.HPanel0
import Unified.Joint104.HPanel1
import Unified.Joint104.HPanel2
import Unified.Joint104.HPanel3
import Unified.Joint104.HPanel4
import Unified.Joint104.HPanel5
import Unified.Joint104.HPanel6
import Unified.Joint104.HPanel7
import Unified.Joint104.HPanel8
import Unified.Joint104.HPanel9
import Unified.Joint104.HPanel10
import Unified.Joint104.HPanel11
import Unified.Joint104.HPanel12
import Unified.Joint104.HPanel13
import Unified.Joint104.HPanel14
import Unified.Joint104.HPanel15
import Unified.Joint104.HPanel16
import Unified.Joint104.HPanel17
import Unified.Joint104.HPanel18
import Unified.Joint104.HPanel19
import Unified.Joint104.HPanel20
import Unified.Joint104.HPanel21
import Unified.Joint104.HPanel22
import Unified.Joint104.HPanel23
import Unified.Joint104.HPanel24
import Unified.Joint104.HPanel25
import Unified.Joint104.HPanel26
import Unified.Joint104.HPanel27
import Unified.Joint104.HPanel28
import Unified.Joint104.HPanel29
import Unified.Joint104.HPanel30
import Unified.Joint104.HPanel31
import Unified.Joint104.HPanel32
import Unified.Joint104.HPanel33
import Unified.Joint104.HPanel34
import Unified.Joint104.HPanel35
import Unified.Joint104.HPanel36
import Unified.Joint104.HPanel37
import Unified.Joint104.HPanel38
import Unified.Joint104.HPanel39
import Unified.Joint104.HPanel40
import Unified.Joint104.HPanel41
import Unified.Joint104.HPanel42
import Unified.Joint104.HPanel43
import Unified.Joint104.HPanel44
import Unified.Joint104.HPanel45
import Unified.Joint104.HPanel46
import Unified.Joint104.HPanel47
import Unified.Joint104.HPanel48
import Unified.Joint104.HPanel49
import Unified.Joint104.HPanel50
import Unified.Joint104.HPanel51
import Unified.Joint104.HPanel52
import Unified.Joint104.HPanel53
import Unified.Joint104.HPanel54

namespace Joint104.Product
open Literal Literal.Block Literal.Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
theorem origins (i : Nat) (p : Panel) (hp : panels[i]? = some p)
    (v k : Nat) (hv : v < 22) (hk : k < 507) :
    ShiftAt i v p.e p.m ((p.slices.drop (v*20)).take 20) k := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp hp
  subst p
  have h : i ∈ List.range 55 := List.mem_range.mpr (by rw [allChecked.1] at hi; exact hi)
  have eq : List.range 55 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54] := by decide +kernel
  rw [eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact TablePart0.origin v k hv hk
  · exact TablePart1.origin v k hv hk
  · exact TablePart2.origin v k hv hk
  · exact TablePart3.origin v k hv hk
  · exact TablePart4.origin v k hv hk
  · exact TablePart5.origin v k hv hk
  · exact TablePart6.origin v k hv hk
  · exact TablePart7.origin v k hv hk
  · exact TablePart8.origin v k hv hk
  · exact TablePart9.origin v k hv hk
  · exact TablePart10.origin v k hv hk
  · exact TablePart11.origin v k hv hk
  · exact TablePart12.origin v k hv hk
  · exact TablePart13.origin v k hv hk
  · exact TablePart14.origin v k hv hk
  · exact TablePart15.origin v k hv hk
  · exact TablePart16.origin v k hv hk
  · exact TablePart17.origin v k hv hk
  · exact TablePart18.origin v k hv hk
  · exact TablePart19.origin v k hv hk
  · exact TablePart20.origin v k hv hk
  · exact TablePart21.origin v k hv hk
  · exact TablePart22.origin v k hv hk
  · exact TablePart23.origin v k hv hk
  · exact TablePart24.origin v k hv hk
  · exact TablePart25.origin v k hv hk
  · exact TablePart26.origin v k hv hk
  · exact TablePart27.origin v k hv hk
  · exact TablePart28.origin v k hv hk
  · exact TablePart29.origin v k hv hk
  · exact TablePart30.origin v k hv hk
  · exact TablePart31.origin v k hv hk
  · exact TablePart32.origin v k hv hk
  · exact TablePart33.origin v k hv hk
  · exact TablePart34.origin v k hv hk
  · exact TablePart35.origin v k hv hk
  · exact TablePart36.origin v k hv hk
  · exact TablePart37.origin v k hv hk
  · exact TablePart38.origin v k hv hk
  · exact TablePart39.origin v k hv hk
  · exact TablePart40.origin v k hv hk
  · exact TablePart41.origin v k hv hk
  · exact TablePart42.origin v k hv hk
  · exact TablePart43.origin v k hv hk
  · exact TablePart44.origin v k hv hk
  · exact TablePart45.origin v k hv hk
  · exact TablePart46.origin v k hv hk
  · exact TablePart47.origin v k hv hk
  · exact TablePart48.origin v k hv hk
  · exact TablePart49.origin v k hv hk
  · exact TablePart50.origin v k hv hk
  · exact TablePart51.origin v k hv hk
  · exact TablePart52.origin v k hv hk
  · exact TablePart53.origin v k hv hk
  · exact TablePart54.origin v k hv hk
#print axioms origins
end Joint104.Product
