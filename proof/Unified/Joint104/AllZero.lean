import Unified.Joint104.Origin00
import Unified.Joint104.Origin01
import Unified.Joint104.Origin02
import Unified.Joint104.Origin03
import Unified.Joint104.Origin04
import Unified.Joint104.Origin05
import Unified.Joint104.Origin06
import Unified.Joint104.Origin07
import Unified.Joint104.Origin08
import Unified.Joint104.Origin09
import Unified.Joint104.Origin10
import Unified.Joint104.Origin11
import Unified.Joint104.Origin12
import Unified.Joint104.Origin13
import Unified.Joint104.Origin14
import Unified.Joint104.Origin15
import Unified.Joint104.Origin16
import Unified.Joint104.Origin17
import Unified.Joint104.Origin18
import Unified.Joint104.Origin19
import Unified.Joint104.Origin20
import Unified.Joint104.Origin21
import Unified.Joint104.Origin22
import Unified.Joint104.Origin23
import Unified.Joint104.Origin24
import Unified.Joint104.Origin25
import Unified.Joint104.Origin26
import Unified.Joint104.Origin27
import Unified.Joint104.Origin28
import Unified.Joint104.Origin29
import Unified.Joint104.Origin30
import Unified.Joint104.Origin31
import Unified.Joint104.Origin32
import Unified.Joint104.Origin33
import Unified.Joint104.Origin34
import Unified.Joint104.AllRuns
import Unified.Joint104.ControlOrders
namespace Joint104.Control
open Literal
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536

def ZeroVerified (x : Bernstein.Row) (r : Local.Input) (b : Box) (l : Lanes.Leaf) :=
  (∃ d, Cardinal.uncompressed d = Cardinal.expected b ∧ Origin x r b (direct d) ∧ Cut.Valid d r b l ∧ Bernstein.chargeAtZero x = some d.extra) ∨ (∃ d, Cardinal.unpack d = Cardinal.expected b ∧ Origin x r b (compact d) ∧ Transform.Valid d r b l ∧ Bernstein.chargeAtZero x = some d.extra)

theorem panelZero (i : Nat) (hi : i < 35) :
    ∃ b r l x, Bernstein.rows[i]? = some x ∧ boxes[i]? = some b ∧ Local.inputs[i]? = some r ∧
      (Dual.leaves b.id)[0]? = some l ∧ ZeroVerified x r b l := by
  have h : i ∈ List.range 35 := List.mem_range.mpr hi
  have eq : List.range 35 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] := by decide +kernel
  rw [eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨box1,Local.inputs[0],Joint104.Leaves.leaf0_0,Bernstein.row1,rfl,rfl,rfl,rfl,Or.inl ⟨Cut.input0,Cardinal.param0,start0,Cut.row0,error0⟩⟩
  · exact ⟨box2,Local.inputs[1],Joint104.Leaves.leaf1_24,Bernstein.row2,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d1,Cardinal.param1,start1,Transform.checked1,error1⟩⟩
  · exact ⟨box3,Local.inputs[2],Joint104.Leaves.leaf3_16,Bernstein.row3,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d2,Cardinal.param2,start2,Transform.checked2,error2⟩⟩
  · exact ⟨box4,Local.inputs[3],Joint104.Leaves.leaf5_8,Bernstein.row4,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d3,Cardinal.param3,start3,Transform.checked3,error3⟩⟩
  · exact ⟨box5,Local.inputs[4],Joint104.Leaves.leaf7_0,Bernstein.row5,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d4,Cardinal.param4,start4,Transform.checked4,error4⟩⟩
  · exact ⟨box6,Local.inputs[5],Joint104.Leaves.leaf8_27,Bernstein.row6,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d5,Cardinal.param5,start5,Transform.checked5,error5⟩⟩
  · exact ⟨box7,Local.inputs[6],Joint104.Leaves.leaf10_19,Bernstein.row7,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d6,Cardinal.param6,start6,Transform.checked6,error6⟩⟩
  · exact ⟨box8,Local.inputs[7],Joint104.Leaves.leaf12_14,Bernstein.row8,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d7,Cardinal.param7,start7,Transform.checked7,error7⟩⟩
  · exact ⟨box10,Local.inputs[8],Joint104.Leaves.leaf14_6,Bernstein.row10,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d8,Cardinal.param8,start8,Transform.checked8,error8⟩⟩
  · exact ⟨box11,Local.inputs[9],Joint104.Leaves.leaf15_30,Bernstein.row11,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d9,Cardinal.param9,start9,Transform.checked9,error9⟩⟩
  · exact ⟨box12,Local.inputs[10],Joint104.Leaves.leaf17_22,Bernstein.row12,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d10,Cardinal.param10,start10,Transform.checked10,error10⟩⟩
  · exact ⟨box13,Local.inputs[11],Joint104.Leaves.leaf19_14,Bernstein.row13,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d11,Cardinal.param11,start11,Transform.checked11,error11⟩⟩
  · exact ⟨box14,Local.inputs[12],Joint104.Leaves.leaf21_6,Bernstein.row14,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d12,Cardinal.param12,start12,Transform.checked12,error12⟩⟩
  · exact ⟨box15,Local.inputs[13],Joint104.Leaves.leaf22_30,Bernstein.row15,rfl,rfl,rfl,rfl,Or.inl ⟨Cut.input13,Cardinal.param13,start13,Cut.row13,error13⟩⟩
  · exact ⟨box16,Local.inputs[14],Joint104.Leaves.leaf24_22,Bernstein.row16,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d14,Cardinal.param14,start14,Transform.checked14,error14⟩⟩
  · exact ⟨box17,Local.inputs[15],Joint104.Leaves.leaf26_20,Bernstein.row17,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d15,Cardinal.param15,start15,Transform.checked15,error15⟩⟩
  · exact ⟨box18,Local.inputs[16],Joint104.Leaves.leaf28_12,Bernstein.row18,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d16,Cardinal.param16,start16,Transform.checked16,error16⟩⟩
  · exact ⟨box19,Local.inputs[17],Joint104.Leaves.leaf30_7,Bernstein.row19,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d17,Cardinal.param17,start17,Transform.checked17,error17⟩⟩
  · exact ⟨box20,Local.inputs[18],Joint104.Leaves.leaf31_31,Bernstein.row20,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d18,Cardinal.param18,start18,Transform.checked18,error18⟩⟩
  · exact ⟨box21,Local.inputs[19],Joint104.Leaves.leaf33_23,Bernstein.row21,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d19,Cardinal.param19,start19,Transform.checked19,error19⟩⟩
  · exact ⟨box22,Local.inputs[20],Joint104.Leaves.leaf35_15,Bernstein.row22,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d20,Cardinal.param20,start20,Transform.checked20,error20⟩⟩
  · exact ⟨box23,Local.inputs[21],Joint104.Leaves.leaf37_7,Bernstein.row23,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d21,Cardinal.param21,start21,Transform.checked21,error21⟩⟩
  · exact ⟨box24,Local.inputs[22],Joint104.Leaves.leaf38_31,Bernstein.row24,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d22,Cardinal.param22,start22,Transform.checked22,error22⟩⟩
  · exact ⟨box25,Local.inputs[23],Joint104.Leaves.leaf40_23,Bernstein.row25,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d23,Cardinal.param23,start23,Transform.checked23,error23⟩⟩
  · exact ⟨box26,Local.inputs[24],Joint104.Leaves.leaf42_15,Bernstein.row26,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d24,Cardinal.param24,start24,Transform.checked24,error24⟩⟩
  · exact ⟨box27,Local.inputs[25],Joint104.Leaves.leaf44_7,Bernstein.row27,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d25,Cardinal.param25,start25,Transform.checked25,error25⟩⟩
  · exact ⟨box28,Local.inputs[26],Joint104.Leaves.leaf45_31,Bernstein.row28,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d26,Cardinal.param26,start26,Transform.checked26,error26⟩⟩
  · exact ⟨box29,Local.inputs[27],Joint104.Leaves.leaf47_23,Bernstein.row29,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d27,Cardinal.param27,start27,Transform.checked27,error27⟩⟩
  · exact ⟨box30,Local.inputs[28],Joint104.Leaves.leaf49_15,Bernstein.row30,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d28,Cardinal.param28,start28,Transform.checked28,error28⟩⟩
  · exact ⟨box31,Local.inputs[29],Joint104.Leaves.leaf51_7,Bernstein.row31,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d29,Cardinal.param29,start29,Transform.checked29,error29⟩⟩
  · exact ⟨box32,Local.inputs[30],Joint104.Leaves.leaf52_31,Bernstein.row32,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d30,Cardinal.param30,start30,Transform.checked30,error30⟩⟩
  · exact ⟨box33,Local.inputs[31],Joint104.Leaves.leaf54_23,Bernstein.row33,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d31,Cardinal.param31,start31,Transform.checked31,error31⟩⟩
  · exact ⟨box34,Local.inputs[32],Joint104.Leaves.leaf56_15,Bernstein.row34,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d32,Cardinal.param32,start32,Transform.checked32,error32⟩⟩
  · exact ⟨box35,Local.inputs[33],Joint104.Leaves.leaf58_7,Bernstein.row35,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d33,Cardinal.param33,start33,Transform.checked33,error33⟩⟩
  · exact ⟨box36,Local.inputs[34],Joint104.Leaves.leaf59_31,Bernstein.row36,rfl,rfl,rfl,rfl,Or.inr ⟨Transform.d34,Cardinal.param34,start34,Transform.checked34,error34⟩⟩

#print axioms panelZero
end Joint104.Control
