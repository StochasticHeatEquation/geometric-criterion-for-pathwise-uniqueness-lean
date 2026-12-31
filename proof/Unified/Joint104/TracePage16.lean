import Unified.Joint104.TraceRun2048
import Unified.Joint104.TraceRun2052
import Unified.Joint104.TraceRun2056
import Unified.Joint104.TraceRun2060
import Unified.Joint104.TraceRun2064
import Unified.Joint104.TraceRun2068
import Unified.Joint104.TraceRun2072
import Unified.Joint104.TraceRun2076
import Unified.Joint104.TraceRun2080
import Unified.Joint104.TraceRun2084
import Unified.Joint104.TraceRun2088
import Unified.Joint104.TraceRun2092
import Unified.Joint104.TraceRun2096
import Unified.Joint104.TraceRun2100
import Unified.Joint104.TraceRun2104
import Unified.Joint104.TraceRun2108
import Unified.Joint104.TraceRun2112
import Unified.Joint104.TraceRun2116
import Unified.Joint104.TraceRun2120
import Unified.Joint104.TraceRun2124
import Unified.Joint104.TraceRun2128
import Unified.Joint104.TraceRun2132
import Unified.Joint104.TraceRun2136
import Unified.Joint104.TraceRun2140
import Unified.Joint104.TraceRun2144
import Unified.Joint104.TraceRun2148
import Unified.Joint104.TraceRun2152
import Unified.Joint104.TraceRun2156
import Unified.Joint104.TraceRun2160
import Unified.Joint104.TraceRun2164
import Unified.Joint104.TraceRun2168
import Unified.Joint104.TraceRun2172

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page16 : Aligned Joint104.Angular.Entries16 Angular.bounds16 :=
  realize (chain (chain (chain (chain (chain run2048 run2052) (chain run2056 run2060)) (chain (chain run2064 run2068) (chain run2072 run2076))) (chain (chain (chain run2080 run2084) (chain run2088 run2092)) (chain (chain run2096 run2100) (chain run2104 run2108)))) (chain (chain (chain (chain run2112 run2116) (chain run2120 run2124)) (chain (chain run2128 run2132) (chain run2136 run2140))) (chain (chain (chain run2144 run2148) (chain run2152 run2156)) (chain (chain run2160 run2164) (chain run2168 run2172))))) rfl rfl
#print axioms page16
end Joint104.Literal.AngularCompletion
