import Unified.Joint104.BoxBinding
import Unified.Joint104.ControlTable
import Unified.Joint104.PositiveBox1
import Unified.Joint104.PositiveBox2
import Unified.Joint104.PositiveBox3
import Unified.Joint104.PositiveBox4
import Unified.Joint104.PositiveBox5
import Unified.Joint104.PositiveBox6
import Unified.Joint104.PositiveBox7
import Unified.Joint104.PositiveBox8
import Unified.Joint104.PositiveBox10
import Unified.Joint104.PositiveBox11
import Unified.Joint104.PositiveBox12
import Unified.Joint104.PositiveBox13
import Unified.Joint104.PositiveBox14
import Unified.Joint104.PositiveBox15
import Unified.Joint104.PositiveBox16
import Unified.Joint104.PositiveBox17
import Unified.Joint104.PositiveBox18
import Unified.Joint104.PositiveBox19
import Unified.Joint104.PositiveBox20
import Unified.Joint104.PositiveBox21
import Unified.Joint104.PositiveBox22
import Unified.Joint104.PositiveBox23
import Unified.Joint104.PositiveBox24
import Unified.Joint104.PositiveBox25
import Unified.Joint104.PositiveBox26
import Unified.Joint104.PositiveBox27
import Unified.Joint104.PositiveBox28
import Unified.Joint104.PositiveBox29
import Unified.Joint104.PositiveBox30
import Unified.Joint104.PositiveBox31
import Unified.Joint104.PositiveBox32
import Unified.Joint104.PositiveBox33
import Unified.Joint104.PositiveBox34
import Unified.Joint104.PositiveBox35
import Unified.Joint104.PositiveBox36

namespace Joint104.Control
open Literal
set_option maxRecDepth 65536
set_option maxHeartbeats 180000000

def AllPositive (b : Box) (r : Local.Input) (s : Data) :=
  ∀ p, 0 < p → p ≤ 55 → PositivePanel b r s (Dual.leaves b.id) p

theorem generatedBoxes (i : Nat) (hi : i < 35) :
    ∃ r row b s, Local.inputs[i]? = some r ∧ Bernstein.rows[i]? = some row ∧
      boxes[i]? = some b ∧ Source r row b s ∧ AllPositive b r s := by
  have h : i ∈ List.range 35 := List.mem_range.mpr hi
  have eq : List.range 35 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] := by decide +kernel
  rw [eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨Local.inputs[0],Bernstein.row1,box1,data0,rfl,rfl,rfl,source0,positive1⟩
  · exact ⟨Local.inputs[1],Bernstein.row2,box2,data1,rfl,rfl,rfl,source1,positive2⟩
  · exact ⟨Local.inputs[2],Bernstein.row3,box3,data2,rfl,rfl,rfl,source2,positive3⟩
  · exact ⟨Local.inputs[3],Bernstein.row4,box4,data3,rfl,rfl,rfl,source3,positive4⟩
  · exact ⟨Local.inputs[4],Bernstein.row5,box5,data4,rfl,rfl,rfl,source4,positive5⟩
  · exact ⟨Local.inputs[5],Bernstein.row6,box6,data5,rfl,rfl,rfl,source5,positive6⟩
  · exact ⟨Local.inputs[6],Bernstein.row7,box7,data6,rfl,rfl,rfl,source6,positive7⟩
  · exact ⟨Local.inputs[7],Bernstein.row8,box8,data7,rfl,rfl,rfl,source7,positive8⟩
  · exact ⟨Local.inputs[8],Bernstein.row10,box10,data8,rfl,rfl,rfl,source8,positive10⟩
  · exact ⟨Local.inputs[9],Bernstein.row11,box11,data9,rfl,rfl,rfl,source9,positive11⟩
  · exact ⟨Local.inputs[10],Bernstein.row12,box12,data10,rfl,rfl,rfl,source10,positive12⟩
  · exact ⟨Local.inputs[11],Bernstein.row13,box13,data11,rfl,rfl,rfl,source11,positive13⟩
  · exact ⟨Local.inputs[12],Bernstein.row14,box14,data12,rfl,rfl,rfl,source12,positive14⟩
  · exact ⟨Local.inputs[13],Bernstein.row15,box15,data13,rfl,rfl,rfl,source13,positive15⟩
  · exact ⟨Local.inputs[14],Bernstein.row16,box16,data14,rfl,rfl,rfl,source14,positive16⟩
  · exact ⟨Local.inputs[15],Bernstein.row17,box17,data15,rfl,rfl,rfl,source15,positive17⟩
  · exact ⟨Local.inputs[16],Bernstein.row18,box18,data16,rfl,rfl,rfl,source16,positive18⟩
  · exact ⟨Local.inputs[17],Bernstein.row19,box19,data17,rfl,rfl,rfl,source17,positive19⟩
  · exact ⟨Local.inputs[18],Bernstein.row20,box20,data18,rfl,rfl,rfl,source18,positive20⟩
  · exact ⟨Local.inputs[19],Bernstein.row21,box21,data19,rfl,rfl,rfl,source19,positive21⟩
  · exact ⟨Local.inputs[20],Bernstein.row22,box22,data20,rfl,rfl,rfl,source20,positive22⟩
  · exact ⟨Local.inputs[21],Bernstein.row23,box23,data21,rfl,rfl,rfl,source21,positive23⟩
  · exact ⟨Local.inputs[22],Bernstein.row24,box24,data22,rfl,rfl,rfl,source22,positive24⟩
  · exact ⟨Local.inputs[23],Bernstein.row25,box25,data23,rfl,rfl,rfl,source23,positive25⟩
  · exact ⟨Local.inputs[24],Bernstein.row26,box26,data24,rfl,rfl,rfl,source24,positive26⟩
  · exact ⟨Local.inputs[25],Bernstein.row27,box27,data25,rfl,rfl,rfl,source25,positive27⟩
  · exact ⟨Local.inputs[26],Bernstein.row28,box28,data26,rfl,rfl,rfl,source26,positive28⟩
  · exact ⟨Local.inputs[27],Bernstein.row29,box29,data27,rfl,rfl,rfl,source27,positive29⟩
  · exact ⟨Local.inputs[28],Bernstein.row30,box30,data28,rfl,rfl,rfl,source28,positive30⟩
  · exact ⟨Local.inputs[29],Bernstein.row31,box31,data29,rfl,rfl,rfl,source29,positive31⟩
  · exact ⟨Local.inputs[30],Bernstein.row32,box32,data30,rfl,rfl,rfl,source30,positive32⟩
  · exact ⟨Local.inputs[31],Bernstein.row33,box33,data31,rfl,rfl,rfl,source31,positive33⟩
  · exact ⟨Local.inputs[32],Bernstein.row34,box34,data32,rfl,rfl,rfl,source32,positive34⟩
  · exact ⟨Local.inputs[33],Bernstein.row35,box35,data33,rfl,rfl,rfl,source33,positive35⟩
  · exact ⟨Local.inputs[34],Bernstein.row36,box36,data34,rfl,rfl,rfl,source34,positive36⟩

def OnRecord (i : Nat) (d : Theory01.Usage.Data) :=
  ∃ b r row s l,
    boxes[i]? = some b ∧ Local.inputs[i]? = some r ∧ Bernstein.rows[i]? = some row ∧
    b.id = d.box ∧ Bernstein.Good row r b ∧ Source r row b s ∧
    (Dual.leaves d.box)[0]? = some l ∧ ZeroVerified row r b l ∧ Literal.Lanes.Result l ∧
    (∀ p, 0 < p → p ≤ 55 → PositivePanel b r s (Dual.leaves d.box) p ∧
      ScalarPanel b r s (Dual.leaves d.box) p ∧ FromTable b r s (Dual.leaves d.box) p) ∧
    Dual.Stream d

theorem sameRecord {i : Nat} {d : Theory01.Usage.Data}
    (hd : payload.data[i]? = some d) : OnRecord i d := by
  obtain ⟨b,r,row,s,l,hb,hr,hrow,id,good,origin,hl,z,t,stream⟩ := recordAt hd
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hd
  rw [(locations certified).2.1] at hi
  obtain ⟨u,x,y,v,hu,hx,hy,base,h⟩ := generatedBoxes i hi
  have a := Option.some.inj (hu.symm.trans hr)
  have c := Option.some.inj (hx.symm.trans hrow)
  have e := Option.some.inj (hy.symm.trans hb)
  subst u x y
  have same := Option.some.inj (base.symm.trans origin)
  subst v
  refine ⟨b,r,row,s,l,hb,hr,hrow,id,good,origin,hl,z,t,?_,stream⟩
  rw [←id]
  exact fun p a c => ⟨h p a c,scalarPanel (h p a c),fromTable (h p a c) c⟩

#print axioms generatedBoxes
#print axioms sameRecord
end Joint104.Control
