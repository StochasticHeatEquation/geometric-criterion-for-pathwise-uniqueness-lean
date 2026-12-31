import Unified.Joint104.TraceRun0256
import Unified.Joint104.TraceRun0260
import Unified.Joint104.TraceRun0264
import Unified.Joint104.TraceRun0268
import Unified.Joint104.TraceRun0272
import Unified.Joint104.TraceRun0276
import Unified.Joint104.TraceRun0280
import Unified.Joint104.TraceRun0284
import Unified.Joint104.TraceRun0288
import Unified.Joint104.TraceRun0292
import Unified.Joint104.TraceRun0296
import Unified.Joint104.TraceRun0300
import Unified.Joint104.TraceRun0304
import Unified.Joint104.TraceRun0308
import Unified.Joint104.TraceRun0312
import Unified.Joint104.TraceRun0316
import Unified.Joint104.TraceRun0320
import Unified.Joint104.TraceRun0324
import Unified.Joint104.TraceRun0328
import Unified.Joint104.TraceRun0332
import Unified.Joint104.TraceRun0336
import Unified.Joint104.TraceRun0340
import Unified.Joint104.TraceRun0344
import Unified.Joint104.TraceRun0348
import Unified.Joint104.TraceRun0352
import Unified.Joint104.TraceRun0356
import Unified.Joint104.TraceRun0360
import Unified.Joint104.TraceRun0364
import Unified.Joint104.TraceRun0368
import Unified.Joint104.TraceRun0372
import Unified.Joint104.TraceRun0376
import Unified.Joint104.TraceRun0380

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page02 : Aligned Joint104.Angular.Entries02 Angular.bounds02 :=
  realize (chain (chain (chain (chain (chain run256 run260) (chain run264 run268)) (chain (chain run272 run276) (chain run280 run284))) (chain (chain (chain run288 run292) (chain run296 run300)) (chain (chain run304 run308) (chain run312 run316)))) (chain (chain (chain (chain run320 run324) (chain run328 run332)) (chain (chain run336 run340) (chain run344 run348))) (chain (chain (chain run352 run356) (chain run360 run364)) (chain (chain run368 run372) (chain run376 run380))))) rfl rfl
#print axioms page02
end Joint104.Literal.AngularCompletion
