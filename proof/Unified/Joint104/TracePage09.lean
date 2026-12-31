import Unified.Joint104.TraceRun1152
import Unified.Joint104.TraceRun1156
import Unified.Joint104.TraceRun1160
import Unified.Joint104.TraceRun1164
import Unified.Joint104.TraceRun1168
import Unified.Joint104.TraceRun1172
import Unified.Joint104.TraceRun1176
import Unified.Joint104.TraceRun1180
import Unified.Joint104.TraceRun1184
import Unified.Joint104.TraceRun1188
import Unified.Joint104.TraceRun1192
import Unified.Joint104.TraceRun1196
import Unified.Joint104.TraceRun1200
import Unified.Joint104.TraceRun1204
import Unified.Joint104.TraceRun1208
import Unified.Joint104.TraceRun1212
import Unified.Joint104.TraceRun1216
import Unified.Joint104.TraceRun1220
import Unified.Joint104.TraceRun1224
import Unified.Joint104.TraceRun1228
import Unified.Joint104.TraceRun1232
import Unified.Joint104.TraceRun1236
import Unified.Joint104.TraceRun1240
import Unified.Joint104.TraceRun1244
import Unified.Joint104.TraceRun1248
import Unified.Joint104.TraceRun1252
import Unified.Joint104.TraceRun1256
import Unified.Joint104.TraceRun1260
import Unified.Joint104.TraceRun1264
import Unified.Joint104.TraceRun1268
import Unified.Joint104.TraceRun1272
import Unified.Joint104.TraceRun1276

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page09 : Aligned Joint104.Angular.Entries09 Angular.bounds09 :=
  realize (chain (chain (chain (chain (chain run1152 run1156) (chain run1160 run1164)) (chain (chain run1168 run1172) (chain run1176 run1180))) (chain (chain (chain run1184 run1188) (chain run1192 run1196)) (chain (chain run1200 run1204) (chain run1208 run1212)))) (chain (chain (chain (chain run1216 run1220) (chain run1224 run1228)) (chain (chain run1232 run1236) (chain run1240 run1244))) (chain (chain (chain run1248 run1252) (chain run1256 run1260)) (chain (chain run1264 run1268) (chain run1272 run1276))))) rfl rfl
#print axioms page09
end Joint104.Literal.AngularCompletion
