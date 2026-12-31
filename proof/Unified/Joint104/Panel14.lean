import Unified.Joint104.Slice14_0
import Unified.Joint104.Slice14_1
import Unified.Joint104.Slice14_2
import Unified.Joint104.Slice14_3
import Unified.Joint104.Slice14_4
import Unified.Joint104.Slice14_5
import Unified.Joint104.Slice14_6
import Unified.Joint104.Slice14_7
import Unified.Joint104.Slice14_8
import Unified.Joint104.Slice14_9
import Unified.Joint104.Slice14_10
import Unified.Joint104.Slice14_11
import Unified.Joint104.Slice14_12
import Unified.Joint104.Slice14_13
import Unified.Joint104.Slice14_14
import Unified.Joint104.Slice14_15
import Unified.Joint104.Slice14_16
import Unified.Joint104.Slice14_17
import Unified.Joint104.Slice14_18
import Unified.Joint104.Slice14_19
import Unified.Joint104.Slice14_20
import Unified.Joint104.Slice14_21
namespace Joint104.Literal.Block.TablePart14
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
noncomputable def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21
theorem checked : Certified Table.data14 (Table.edits 14) 14 err boundW 0 rows 440 := by
  have h := combine ok0 (combine ok1 (combine ok2 (combine ok3 (combine ok4 (combine ok5 (combine ok6 (combine ok7 (combine ok8 (combine ok9 (combine ok10 (combine ok11 (combine ok12 (combine ok13 (combine ok14 (combine ok15 (combine ok16 (combine ok17 (combine ok18 (combine ok19 (combine ok20 (ok21)))))))))))))))))))))
  exact h
theorem exactPanel : Exact cols Table.data14 (Table.edits 14) 14 2506347 26959807200620203715507316303894749450520470130217777050718529310778 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927 rows :=
  panel_sound cols_ok checked.1 checked.2.1
#print axioms exactPanel
end Joint104.Literal.Block.TablePart14
