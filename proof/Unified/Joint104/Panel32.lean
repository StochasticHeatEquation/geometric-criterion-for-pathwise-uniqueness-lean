import Unified.Joint104.Slice32_0
import Unified.Joint104.Slice32_1
import Unified.Joint104.Slice32_2
import Unified.Joint104.Slice32_3
import Unified.Joint104.Slice32_4
import Unified.Joint104.Slice32_5
import Unified.Joint104.Slice32_6
import Unified.Joint104.Slice32_7
import Unified.Joint104.Slice32_8
import Unified.Joint104.Slice32_9
import Unified.Joint104.Slice32_10
import Unified.Joint104.Slice32_11
import Unified.Joint104.Slice32_12
import Unified.Joint104.Slice32_13
import Unified.Joint104.Slice32_14
import Unified.Joint104.Slice32_15
import Unified.Joint104.Slice32_16
import Unified.Joint104.Slice32_17
import Unified.Joint104.Slice32_18
import Unified.Joint104.Slice32_19
import Unified.Joint104.Slice32_20
import Unified.Joint104.Slice32_21
namespace Joint104.Literal.Block.TablePart32
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
noncomputable def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21
theorem checked : Certified Table.data32 (Table.edits 32) 32 err boundW 0 rows 440 := by
  have h := combine ok0 (combine ok1 (combine ok2 (combine ok3 (combine ok4 (combine ok5 (combine ok6 (combine ok7 (combine ok8 (combine ok9 (combine ok10 (combine ok11 (combine ok12 (combine ok13 (combine ok14 (combine ok15 (combine ok16 (combine ok17 (combine ok18 (combine ok19 (combine ok20 (ok21)))))))))))))))))))))
  exact h
theorem exactPanel : Exact cols Table.data32 (Table.edits 32) 32 277134 26754574519254791829702413246035949013354164093540285598451607489316 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927 rows :=
  panel_sound cols_ok checked.1 checked.2.1
#print axioms exactPanel
end Joint104.Literal.Block.TablePart32
