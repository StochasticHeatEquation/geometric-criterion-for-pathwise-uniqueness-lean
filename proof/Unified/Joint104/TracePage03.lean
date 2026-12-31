import Unified.Joint104.TraceRun0384
import Unified.Joint104.TraceRun0388
import Unified.Joint104.TraceRun0392
import Unified.Joint104.TraceRun0396
import Unified.Joint104.TraceRun0400
import Unified.Joint104.TraceRun0404
import Unified.Joint104.TraceRun0408
import Unified.Joint104.TraceRun0412
import Unified.Joint104.TraceRun0416
import Unified.Joint104.TraceRun0420
import Unified.Joint104.TraceRun0424
import Unified.Joint104.TraceRun0428
import Unified.Joint104.TraceRun0432
import Unified.Joint104.TraceRun0436
import Unified.Joint104.TraceRun0440
import Unified.Joint104.TraceRun0444
import Unified.Joint104.TraceRun0448
import Unified.Joint104.TraceRun0452
import Unified.Joint104.TraceRun0456
import Unified.Joint104.TraceRun0460
import Unified.Joint104.TraceRun0464
import Unified.Joint104.TraceRun0468
import Unified.Joint104.TraceRun0472
import Unified.Joint104.TraceRun0476
import Unified.Joint104.TraceRun0480
import Unified.Joint104.TraceRun0484
import Unified.Joint104.TraceRun0488
import Unified.Joint104.TraceRun0492
import Unified.Joint104.TraceRun0496
import Unified.Joint104.TraceRun0500
import Unified.Joint104.TraceRun0504
import Unified.Joint104.TraceRun0508

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page03 : Aligned Joint104.Angular.Entries03 Angular.bounds03 :=
  realize (chain (chain (chain (chain (chain run384 run388) (chain run392 run396)) (chain (chain run400 run404) (chain run408 run412))) (chain (chain (chain run416 run420) (chain run424 run428)) (chain (chain run432 run436) (chain run440 run444)))) (chain (chain (chain (chain run448 run452) (chain run456 run460)) (chain (chain run464 run468) (chain run472 run476))) (chain (chain (chain run480 run484) (chain run488 run492)) (chain (chain run496 run500) (chain run504 run508))))) rfl rfl
#print axioms page03
end Joint104.Literal.AngularCompletion
