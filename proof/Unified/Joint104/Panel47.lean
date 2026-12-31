import Unified.Joint104.Slice47_0
import Unified.Joint104.Slice47_1
import Unified.Joint104.Slice47_2
import Unified.Joint104.Slice47_3
import Unified.Joint104.Slice47_4
import Unified.Joint104.Slice47_5
import Unified.Joint104.Slice47_6
import Unified.Joint104.Slice47_7
import Unified.Joint104.Slice47_8
import Unified.Joint104.Slice47_9
import Unified.Joint104.Slice47_10
import Unified.Joint104.Slice47_11
import Unified.Joint104.Slice47_12
import Unified.Joint104.Slice47_13
import Unified.Joint104.Slice47_14
import Unified.Joint104.Slice47_15
import Unified.Joint104.Slice47_16
import Unified.Joint104.Slice47_17
import Unified.Joint104.Slice47_18
import Unified.Joint104.Slice47_19
import Unified.Joint104.Slice47_20
import Unified.Joint104.Slice47_21
namespace Joint104.Literal.Block.TablePart47
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
noncomputable def rows := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21
theorem checked : Certified Table.data47 (Table.edits 47) 47 err boundW 0 rows 440 := by
  have h := combine ok0 (combine ok1 (combine ok2 (combine ok3 (combine ok4 (combine ok5 (combine ok6 (combine ok7 (combine ok8 (combine ok9 (combine ok10 (combine ok11 (combine ok12 (combine ok13 (combine ok14 (combine ok15 (combine ok16 (combine ok17 (combine ok18 (combine ok19 (combine ok20 (ok21)))))))))))))))))))))
  exact h
theorem exactPanel : Exact cols Table.data47 (Table.edits 47) 47 277134 6426658955456794106919620694650968695580417847545051779666000713394 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927 rows :=
  panel_sound cols_ok checked.1 checked.2.1
#print axioms exactPanel
end Joint104.Literal.Block.TablePart47
