import Unified.Joint104.TraceRun1024
import Unified.Joint104.TraceRun1028
import Unified.Joint104.TraceRun1032
import Unified.Joint104.TraceRun1036
import Unified.Joint104.TraceRun1040
import Unified.Joint104.TraceRun1044
import Unified.Joint104.TraceRun1048
import Unified.Joint104.TraceRun1052
import Unified.Joint104.TraceRun1056
import Unified.Joint104.TraceRun1060
import Unified.Joint104.TraceRun1064
import Unified.Joint104.TraceRun1068
import Unified.Joint104.TraceRun1072
import Unified.Joint104.TraceRun1076
import Unified.Joint104.TraceRun1080
import Unified.Joint104.TraceRun1084
import Unified.Joint104.TraceRun1088
import Unified.Joint104.TraceRun1092
import Unified.Joint104.TraceRun1096
import Unified.Joint104.TraceRun1100
import Unified.Joint104.TraceRun1104
import Unified.Joint104.TraceRun1108
import Unified.Joint104.TraceRun1112
import Unified.Joint104.TraceRun1116
import Unified.Joint104.TraceRun1120
import Unified.Joint104.TraceRun1124
import Unified.Joint104.TraceRun1128
import Unified.Joint104.TraceRun1132
import Unified.Joint104.TraceRun1136
import Unified.Joint104.TraceRun1140
import Unified.Joint104.TraceRun1144
import Unified.Joint104.TraceRun1148

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page08 : Aligned Joint104.Angular.Entries08 Angular.bounds08 :=
  realize (chain (chain (chain (chain (chain run1024 run1028) (chain run1032 run1036)) (chain (chain run1040 run1044) (chain run1048 run1052))) (chain (chain (chain run1056 run1060) (chain run1064 run1068)) (chain (chain run1072 run1076) (chain run1080 run1084)))) (chain (chain (chain (chain run1088 run1092) (chain run1096 run1100)) (chain (chain run1104 run1108) (chain run1112 run1116))) (chain (chain (chain run1120 run1124) (chain run1128 run1132)) (chain (chain run1136 run1140) (chain run1144 run1148))))) rfl rfl
#print axioms page08
end Joint104.Literal.AngularCompletion
