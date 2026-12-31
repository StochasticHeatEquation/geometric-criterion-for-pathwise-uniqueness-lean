import Unified.Joint104.Data0
import Unified.Joint104.Data1
import Unified.Joint104.Data2
import Unified.Joint104.Data3
import Unified.Joint104.Data4
import Unified.Joint104.Data5
import Unified.Joint104.Data6
import Unified.Joint104.Data7
import Unified.Joint104.Data8
import Unified.Joint104.Data9
import Unified.Joint104.Data10
import Unified.Joint104.Data11
import Unified.Joint104.Data12
import Unified.Joint104.Data13
import Unified.Joint104.Data14
import Unified.Joint104.Data15
import Unified.Joint104.Data16
import Unified.Joint104.Data17
import Unified.Joint104.Data18
import Unified.Joint104.Data19
import Unified.Joint104.Data20
import Unified.Joint104.Data21
import Unified.Joint104.Data22
import Unified.Joint104.Data23
import Unified.Joint104.Data24
import Unified.Joint104.Data25
import Unified.Joint104.Data26
import Unified.Joint104.Data27
import Unified.Joint104.Data28
import Unified.Joint104.Data29
import Unified.Joint104.Data30
import Unified.Joint104.Data31
import Unified.Joint104.Data32
import Unified.Joint104.Data33
import Unified.Joint104.Data34
import Unified.Joint104.Data35
import Unified.Joint104.Data36
import Unified.Joint104.Data37
import Unified.Joint104.Data38
import Unified.Joint104.Data39
import Unified.Joint104.Data40
import Unified.Joint104.Data41
import Unified.Joint104.Data42
import Unified.Joint104.Data43
import Unified.Joint104.Data44
import Unified.Joint104.Data45
import Unified.Joint104.Data46
import Unified.Joint104.Data47
import Unified.Joint104.Data48
import Unified.Joint104.Data49
import Unified.Joint104.Data50
import Unified.Joint104.Data51
import Unified.Joint104.Data52
import Unified.Joint104.Data53
import Unified.Joint104.Data54
namespace Joint104.Literal.Table
set_option maxRecDepth 8192
def panels := [data0, data1, data2, data3, data4, data5, data6, data7, data8, data9, data10, data11, data12, data13, data14, data15, data16, data17, data18, data19, data20, data21, data22, data23, data24, data25, data26, data27, data28, data29, data30, data31, data32, data33, data34, data35, data36, data37, data38, data39, data40, data41, data42, data43, data44, data45, data46, data47, data48, data49, data50, data51, data52, data53, data54]
theorem all_panels : panels.length = 55 ∧ ∀ xs ∈ panels, ValidPanel xs := by
  refine ⟨by decide +kernel,?_⟩
  intro xs hx
  simp only [panels,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
  · exact ok39
  · exact ok40
  · exact ok41
  · exact ok42
  · exact ok43
  · exact ok44
  · exact ok45
  · exact ok46
  · exact ok47
  · exact ok48
  · exact ok49
  · exact ok50
  · exact ok51
  · exact ok52
  · exact ok53
  · exact ok54
theorem magnitude (p : Fin 55) (i : Fin 108680) :
    (atIndex (panels.get ⟨p.val,by rw [all_panels.1]; exact p.isLt⟩) i.val).natAbs < 2^52 :=
  every (all_panels.2 _ (List.getElem_mem _)) _ i.isLt
#print axioms magnitude
end Joint104.Literal.Table
