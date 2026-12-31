import Unified.Joint104.Slice3_0
import Unified.Joint104.Slice3_1
import Unified.Joint104.Slice3_2
import Unified.Joint104.Slice3_3
import Unified.Joint104.Slice3_4
import Unified.Joint104.Slice3_5
import Unified.Joint104.Slice3_6
import Unified.Joint104.Slice3_7
import Unified.Joint104.Slice3_8
import Unified.Joint104.Slice3_9
import Unified.Joint104.Slice3_10
import Unified.Joint104.Slice3_11
import Unified.Joint104.Slice3_12
import Unified.Joint104.Slice3_13
import Unified.Joint104.Slice3_14
import Unified.Joint104.Slice3_15
import Unified.Joint104.Slice3_16
import Unified.Joint104.Slice3_17
import Unified.Joint104.Slice3_18
import Unified.Joint104.Slice3_19
import Unified.Joint104.Slice3_20
import Unified.Joint104.Slice3_21
namespace Joint104.Literal.Block.TablePart3
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
noncomputable def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21
theorem checked : Certified Table.data3 (Table.edits 3) 3 err boundW 0 rows 440 := by
  have h := combine ok0 (combine ok1 (combine ok2 (combine ok3 (combine ok4 (combine ok5 (combine ok6 (combine ok7 (combine ok8 (combine ok9 (combine ok10 (combine ok11 (combine ok12 (combine ok13 (combine ok14 (combine ok15 (combine ok16 (combine ok17 (combine ok18 (combine ok19 (combine ok20 (ok21)))))))))))))))))))))
  exact h
theorem exactPanel : Exact cols Table.data3 (Table.edits 3) 3 216733779 26959945054771394248156416955512949479072614875084008671234566317509 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927 rows :=
  panel_sound cols_ok checked.1 checked.2.1
#print axioms exactPanel
end Joint104.Literal.Block.TablePart3
