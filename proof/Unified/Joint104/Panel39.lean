import Unified.Joint104.Slice39_0
import Unified.Joint104.Slice39_1
import Unified.Joint104.Slice39_2
import Unified.Joint104.Slice39_3
import Unified.Joint104.Slice39_4
import Unified.Joint104.Slice39_5
import Unified.Joint104.Slice39_6
import Unified.Joint104.Slice39_7
import Unified.Joint104.Slice39_8
import Unified.Joint104.Slice39_9
import Unified.Joint104.Slice39_10
import Unified.Joint104.Slice39_11
import Unified.Joint104.Slice39_12
import Unified.Joint104.Slice39_13
import Unified.Joint104.Slice39_14
import Unified.Joint104.Slice39_15
import Unified.Joint104.Slice39_16
import Unified.Joint104.Slice39_17
import Unified.Joint104.Slice39_18
import Unified.Joint104.Slice39_19
import Unified.Joint104.Slice39_20
import Unified.Joint104.Slice39_21
namespace Joint104.Literal.Block.TablePart39
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
noncomputable def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21
theorem checked : Certified Table.data39 (Table.edits 39) 39 err boundW 0 rows 440 := by
  have h := combine ok0 (combine ok1 (combine ok2 (combine ok3 (combine ok4 (combine ok5 (combine ok6 (combine ok7 (combine ok8 (combine ok9 (combine ok10 (combine ok11 (combine ok12 (combine ok13 (combine ok14 (combine ok15 (combine ok16 (combine ok17 (combine ok18 (combine ok19 (combine ok20 (ok21)))))))))))))))))))))
  exact h
theorem exactPanel : Exact cols Table.data39 (Table.edits 39) 39 277134 23647910253287913660213784649090038161173600785564078788675398538939 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927 rows :=
  panel_sound cols_ok checked.1 checked.2.1
#print axioms exactPanel
end Joint104.Literal.Block.TablePart39
