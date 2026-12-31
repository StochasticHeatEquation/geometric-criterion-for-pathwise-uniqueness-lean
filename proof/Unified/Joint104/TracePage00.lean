import Unified.Joint104.TraceRun0000
import Unified.Joint104.TraceRun0004
import Unified.Joint104.TraceRun0008
import Unified.Joint104.TraceRun0012
import Unified.Joint104.TraceRun0016
import Unified.Joint104.TraceRun0020
import Unified.Joint104.TraceRun0024
import Unified.Joint104.TraceRun0028
import Unified.Joint104.TraceRun0032
import Unified.Joint104.TraceRun0036
import Unified.Joint104.TraceRun0040
import Unified.Joint104.TraceRun0044
import Unified.Joint104.TraceRun0048
import Unified.Joint104.TraceRun0052
import Unified.Joint104.TraceRun0056
import Unified.Joint104.TraceRun0060
import Unified.Joint104.TraceRun0064
import Unified.Joint104.TraceRun0068
import Unified.Joint104.TraceRun0072
import Unified.Joint104.TraceRun0076
import Unified.Joint104.TraceRun0080
import Unified.Joint104.TraceRun0084
import Unified.Joint104.TraceRun0088
import Unified.Joint104.TraceRun0092
import Unified.Joint104.TraceRun0096
import Unified.Joint104.TraceRun0100
import Unified.Joint104.TraceRun0104
import Unified.Joint104.TraceRun0108
import Unified.Joint104.TraceRun0112
import Unified.Joint104.TraceRun0116
import Unified.Joint104.TraceRun0120
import Unified.Joint104.TraceRun0124

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page00 : Aligned Joint104.Angular.Entries00 Angular.bounds00 :=
  realize (chain (chain (chain (chain (chain run0 run4) (chain run8 run12)) (chain (chain run16 run20) (chain run24 run28))) (chain (chain (chain run32 run36) (chain run40 run44)) (chain (chain run48 run52) (chain run56 run60)))) (chain (chain (chain (chain run64 run68) (chain run72 run76)) (chain (chain run80 run84) (chain run88 run92))) (chain (chain (chain run96 run100) (chain run104 run108)) (chain (chain run112 run116) (chain run120 run124))))) rfl rfl
#print axioms page00
end Joint104.Literal.AngularCompletion
