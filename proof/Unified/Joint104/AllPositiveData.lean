import Unified.Joint104.PositiveData00
import Unified.Joint104.PositiveData01
import Unified.Joint104.PositiveData02
import Unified.Joint104.PositiveData03
import Unified.Joint104.PositiveData04
import Unified.Joint104.PositiveData05
import Unified.Joint104.PositiveData06
import Unified.Joint104.PositiveData07
import Unified.Joint104.PositiveData08
import Unified.Joint104.PositiveData09
import Unified.Joint104.PositiveData10
import Unified.Joint104.PositiveData11
import Unified.Joint104.PositiveData12
import Unified.Joint104.PositiveData13
import Unified.Joint104.PositiveData14
import Unified.Joint104.PositiveData15
import Unified.Joint104.PositiveData16
import Unified.Joint104.PositiveData17
import Unified.Joint104.PositiveData18
import Unified.Joint104.PositiveData19
import Unified.Joint104.PositiveData20
import Unified.Joint104.PositiveData21
import Unified.Joint104.PositiveData22
import Unified.Joint104.PositiveData23
import Unified.Joint104.PositiveData24
import Unified.Joint104.PositiveData25
import Unified.Joint104.PositiveData26
import Unified.Joint104.PositiveData27
import Unified.Joint104.PositiveData28
import Unified.Joint104.PositiveData29
import Unified.Joint104.PositiveData30
import Unified.Joint104.PositiveData31
import Unified.Joint104.PositiveData32
import Unified.Joint104.PositiveData33
import Unified.Joint104.PositiveData34
import Unified.Joint104.ControlOrders

namespace Joint104.Control
open Literal
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000
theorem sources (i : Nat) (hi : i < 35) :
    ∃ r row b d, Local.inputs[i]? = some r ∧ Bernstein.rows[i]? = some row ∧
      boxes[i]? = some b ∧ Source r row b d := by
  have h : i ∈ List.range 35 := List.mem_range.mpr hi
  have eq : List.range 35 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] := by decide +kernel
  rw [eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Local.inputs[0],Bernstein.row1,box1,data0,rfl,rfl,rfl,source0⟩
  · exact ⟨Local.inputs[1],Bernstein.row2,box2,data1,rfl,rfl,rfl,source1⟩
  · exact ⟨Local.inputs[2],Bernstein.row3,box3,data2,rfl,rfl,rfl,source2⟩
  · exact ⟨Local.inputs[3],Bernstein.row4,box4,data3,rfl,rfl,rfl,source3⟩
  · exact ⟨Local.inputs[4],Bernstein.row5,box5,data4,rfl,rfl,rfl,source4⟩
  · exact ⟨Local.inputs[5],Bernstein.row6,box6,data5,rfl,rfl,rfl,source5⟩
  · exact ⟨Local.inputs[6],Bernstein.row7,box7,data6,rfl,rfl,rfl,source6⟩
  · exact ⟨Local.inputs[7],Bernstein.row8,box8,data7,rfl,rfl,rfl,source7⟩
  · exact ⟨Local.inputs[8],Bernstein.row10,box10,data8,rfl,rfl,rfl,source8⟩
  · exact ⟨Local.inputs[9],Bernstein.row11,box11,data9,rfl,rfl,rfl,source9⟩
  · exact ⟨Local.inputs[10],Bernstein.row12,box12,data10,rfl,rfl,rfl,source10⟩
  · exact ⟨Local.inputs[11],Bernstein.row13,box13,data11,rfl,rfl,rfl,source11⟩
  · exact ⟨Local.inputs[12],Bernstein.row14,box14,data12,rfl,rfl,rfl,source12⟩
  · exact ⟨Local.inputs[13],Bernstein.row15,box15,data13,rfl,rfl,rfl,source13⟩
  · exact ⟨Local.inputs[14],Bernstein.row16,box16,data14,rfl,rfl,rfl,source14⟩
  · exact ⟨Local.inputs[15],Bernstein.row17,box17,data15,rfl,rfl,rfl,source15⟩
  · exact ⟨Local.inputs[16],Bernstein.row18,box18,data16,rfl,rfl,rfl,source16⟩
  · exact ⟨Local.inputs[17],Bernstein.row19,box19,data17,rfl,rfl,rfl,source17⟩
  · exact ⟨Local.inputs[18],Bernstein.row20,box20,data18,rfl,rfl,rfl,source18⟩
  · exact ⟨Local.inputs[19],Bernstein.row21,box21,data19,rfl,rfl,rfl,source19⟩
  · exact ⟨Local.inputs[20],Bernstein.row22,box22,data20,rfl,rfl,rfl,source20⟩
  · exact ⟨Local.inputs[21],Bernstein.row23,box23,data21,rfl,rfl,rfl,source21⟩
  · exact ⟨Local.inputs[22],Bernstein.row24,box24,data22,rfl,rfl,rfl,source22⟩
  · exact ⟨Local.inputs[23],Bernstein.row25,box25,data23,rfl,rfl,rfl,source23⟩
  · exact ⟨Local.inputs[24],Bernstein.row26,box26,data24,rfl,rfl,rfl,source24⟩
  · exact ⟨Local.inputs[25],Bernstein.row27,box27,data25,rfl,rfl,rfl,source25⟩
  · exact ⟨Local.inputs[26],Bernstein.row28,box28,data26,rfl,rfl,rfl,source26⟩
  · exact ⟨Local.inputs[27],Bernstein.row29,box29,data27,rfl,rfl,rfl,source27⟩
  · exact ⟨Local.inputs[28],Bernstein.row30,box30,data28,rfl,rfl,rfl,source28⟩
  · exact ⟨Local.inputs[29],Bernstein.row31,box31,data29,rfl,rfl,rfl,source29⟩
  · exact ⟨Local.inputs[30],Bernstein.row32,box32,data30,rfl,rfl,rfl,source30⟩
  · exact ⟨Local.inputs[31],Bernstein.row33,box33,data31,rfl,rfl,rfl,source31⟩
  · exact ⟨Local.inputs[32],Bernstein.row34,box34,data32,rfl,rfl,rfl,source32⟩
  · exact ⟨Local.inputs[33],Bernstein.row35,box35,data33,rfl,rfl,rfl,source33⟩
  · exact ⟨Local.inputs[34],Bernstein.row36,box36,data34,rfl,rfl,rfl,source34⟩
#print axioms sources
end Joint104.Control
