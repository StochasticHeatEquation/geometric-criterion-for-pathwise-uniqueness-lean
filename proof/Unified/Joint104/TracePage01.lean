import Unified.Joint104.TraceRun0128
import Unified.Joint104.TraceRun0132
import Unified.Joint104.TraceRun0136
import Unified.Joint104.TraceRun0140
import Unified.Joint104.TraceRun0144
import Unified.Joint104.TraceRun0148
import Unified.Joint104.TraceRun0152
import Unified.Joint104.TraceRun0156
import Unified.Joint104.TraceRun0160
import Unified.Joint104.TraceRun0164
import Unified.Joint104.TraceRun0168
import Unified.Joint104.TraceRun0172
import Unified.Joint104.TraceRun0176
import Unified.Joint104.TraceRun0180
import Unified.Joint104.TraceRun0184
import Unified.Joint104.TraceRun0188
import Unified.Joint104.TraceRun0192
import Unified.Joint104.TraceRun0196
import Unified.Joint104.TraceRun0200
import Unified.Joint104.TraceRun0204
import Unified.Joint104.TraceRun0208
import Unified.Joint104.TraceRun0212
import Unified.Joint104.TraceRun0216
import Unified.Joint104.TraceRun0220
import Unified.Joint104.TraceRun0224
import Unified.Joint104.TraceRun0228
import Unified.Joint104.TraceRun0232
import Unified.Joint104.TraceRun0236
import Unified.Joint104.TraceRun0240
import Unified.Joint104.TraceRun0244
import Unified.Joint104.TraceRun0248
import Unified.Joint104.TraceRun0252

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page01 : Aligned Joint104.Angular.Entries01 Angular.bounds01 :=
  realize (chain (chain (chain (chain (chain run128 run132) (chain run136 run140)) (chain (chain run144 run148) (chain run152 run156))) (chain (chain (chain run160 run164) (chain run168 run172)) (chain (chain run176 run180) (chain run184 run188)))) (chain (chain (chain (chain run192 run196) (chain run200 run204)) (chain (chain run208 run212) (chain run216 run220))) (chain (chain (chain run224 run228) (chain run232 run236)) (chain (chain run240 run244) (chain run248 run252))))) rfl rfl
#print axioms page01
end Joint104.Literal.AngularCompletion
