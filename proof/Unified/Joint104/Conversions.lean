import Unified.Joint104.Grid5
import Unified.Joint104.Grid6
import Unified.Joint104.Grid7
import Unified.Joint104.Grid8
import Unified.Joint104.Grid9
import Unified.Joint104.Grid10
import Unified.Joint104.Grid12
import Unified.Joint104.Grid22
import Unified.Joint104.Grid13
import Unified.Joint104.Grid19
import Unified.Joint104.Orders
namespace Joint104.Literal.Cardinal
open Fixed
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
def orders : List Nat := [5,6,7,8,9,10,12,22]
def conversion : Nat → List (List I)
  | 5 => ys5
  | 6 => ys6
  | 7 => ys7
  | 8 => ys8
  | 9 => ys9
  | 10 => ys10
  | 12 => ys12
  | 22 => ys22
  | _ => []

theorem matrix {n} (h : n ∈ orders) :
    Grid (nodes n) n ∧ computed (nodes n) = conversion n := by
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨valid5.1 ▸ valid5,exact5⟩
  · exact ⟨valid6.1 ▸ valid6,exact6⟩
  · exact ⟨valid7.1 ▸ valid7,exact7⟩
  · exact ⟨valid8.1 ▸ valid8,exact8⟩
  · exact ⟨valid9.1 ▸ valid9,exact9⟩
  · exact ⟨valid10.1 ▸ valid10,exact10⟩
  · exact ⟨valid12.1 ▸ valid12,exact12⟩
  · exact ⟨valid22.1 ▸ valid22,exact22⟩

theorem allOrders :
    Grid xs13 13 ∧ Grid xs19 19 ∧ (∀ b ∈ boxes, b.nx ∈ orders ∧ b.nb ∈ orders) :=
  ⟨valid13,valid19,by decide +kernel⟩

#print axioms matrix
#print axioms allOrders
end Joint104.Literal.Cardinal
