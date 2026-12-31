import Unified.Joint104.Slice5_0
import Unified.Joint104.Slice5_1
import Unified.Joint104.Slice5_2
import Unified.Joint104.Slice5_3
import Unified.Joint104.Slice5_4
import Unified.Joint104.Slice5_5
import Unified.Joint104.Slice5_6
import Unified.Joint104.Slice5_7
import Unified.Joint104.Slice5_8
import Unified.Joint104.Slice5_9
import Unified.Joint104.Slice5_10
import Unified.Joint104.Slice5_11
import Unified.Joint104.Slice5_12
import Unified.Joint104.Slice5_13
import Unified.Joint104.Slice5_14
import Unified.Joint104.Slice5_15
import Unified.Joint104.Slice5_16
import Unified.Joint104.Slice5_17
import Unified.Joint104.Slice5_18
import Unified.Joint104.Slice5_19
import Unified.Joint104.Slice5_20
import Unified.Joint104.Slice5_21
namespace Joint104.Literal.Block.TablePart5
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
noncomputable def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21
theorem checked : Certified Table.data5 (Table.edits 5) 5 err boundW 0 rows 440 := by
  have h := combine ok0 (combine ok1 (combine ok2 (combine ok3 (combine ok4 (combine ok5 (combine ok6 (combine ok7 (combine ok8 (combine ok9 (combine ok10 (combine ok11 (combine ok12 (combine ok13 (combine ok14 (combine ok15 (combine ok16 (combine ok17 (combine ok18 (combine ok19 (combine ok20 (ok21)))))))))))))))))))))
  exact h
theorem exactPanel : Exact cols Table.data5 (Table.edits 5) 5 96286167 26959943039297465794869404188212025782692136413989996902141969385688 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927 rows :=
  panel_sound cols_ok checked.1 checked.2.1
#print axioms exactPanel
end Joint104.Literal.Block.TablePart5
