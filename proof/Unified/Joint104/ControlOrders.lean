import Unified.Joint104.Polys0
import Unified.Joint104.Polys1
import Unified.Joint104.Polys2
import Unified.Joint104.Polys3
import Unified.Joint104.Polys4
import Unified.Joint104.Polys5
import Unified.Joint104.Polys6
import Unified.Joint104.Polys7
import Unified.Joint104.Polys8
import Unified.Joint104.Polys9
import Unified.Joint104.Polys10
import Unified.Joint104.Polys11
import Unified.Joint104.Polys12
import Unified.Joint104.Polys13
import Unified.Joint104.Polys14
import Unified.Joint104.Polys15
import Unified.Joint104.Polys16
import Unified.Joint104.Polys17
import Unified.Joint104.Polys18
import Unified.Joint104.Polys19
import Unified.Joint104.Polys20
import Unified.Joint104.Polys21
import Unified.Joint104.Polys22
import Unified.Joint104.Polys23
import Unified.Joint104.Polys24
import Unified.Joint104.Polys25
import Unified.Joint104.Polys26
import Unified.Joint104.Polys27
import Unified.Joint104.Polys28
import Unified.Joint104.Polys29
import Unified.Joint104.Polys30
import Unified.Joint104.Polys31
import Unified.Joint104.Polys32
import Unified.Joint104.Polys33
import Unified.Joint104.Polys34
namespace Joint104.Bernstein
open Literal Literal.Local
set_option maxHeartbeats 64000000
set_option maxRecDepth 32000

def rows := [row1,row2,row3,row4,row5,row6,row7,row8,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36]
theorem data_orders :
    rows.length = 35 ∧ rows.length = inputs.length ∧ rows.length = boxes.length ∧
    ∀ z ∈ rows.zip (inputs.zip boxes), Good z.1 z.2.1 z.2.2 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro z hz
  simp only [rows,inputs,boxes,List.zip_cons_cons,List.zip_nil_left,
    List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34

#print axioms data_orders
end Joint104.Bernstein
