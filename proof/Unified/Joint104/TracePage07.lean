import Unified.Joint104.TraceRun0896
import Unified.Joint104.TraceRun0900
import Unified.Joint104.TraceRun0904
import Unified.Joint104.TraceRun0908
import Unified.Joint104.TraceRun0912
import Unified.Joint104.TraceRun0916
import Unified.Joint104.TraceRun0920
import Unified.Joint104.TraceRun0924
import Unified.Joint104.TraceRun0928
import Unified.Joint104.TraceRun0932
import Unified.Joint104.TraceRun0936
import Unified.Joint104.TraceRun0940
import Unified.Joint104.TraceRun0944
import Unified.Joint104.TraceRun0948
import Unified.Joint104.TraceRun0952
import Unified.Joint104.TraceRun0956
import Unified.Joint104.TraceRun0960
import Unified.Joint104.TraceRun0964
import Unified.Joint104.TraceRun0968
import Unified.Joint104.TraceRun0972
import Unified.Joint104.TraceRun0976
import Unified.Joint104.TraceRun0980
import Unified.Joint104.TraceRun0984
import Unified.Joint104.TraceRun0988
import Unified.Joint104.TraceRun0992
import Unified.Joint104.TraceRun0996
import Unified.Joint104.TraceRun1000
import Unified.Joint104.TraceRun1004
import Unified.Joint104.TraceRun1008
import Unified.Joint104.TraceRun1012
import Unified.Joint104.TraceRun1016
import Unified.Joint104.TraceRun1020

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page07 : Aligned Joint104.Angular.Entries07 Angular.bounds07 :=
  realize (chain (chain (chain (chain (chain run896 run900) (chain run904 run908)) (chain (chain run912 run916) (chain run920 run924))) (chain (chain (chain run928 run932) (chain run936 run940)) (chain (chain run944 run948) (chain run952 run956)))) (chain (chain (chain (chain run960 run964) (chain run968 run972)) (chain (chain run976 run980) (chain run984 run988))) (chain (chain (chain run992 run996) (chain run1000 run1004)) (chain (chain run1008 run1012) (chain run1016 run1020))))) rfl rfl
#print axioms page07
end Joint104.Literal.AngularCompletion
