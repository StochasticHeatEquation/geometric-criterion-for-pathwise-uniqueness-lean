import Unified.Joint104.TraceRun1408
import Unified.Joint104.TraceRun1412
import Unified.Joint104.TraceRun1416
import Unified.Joint104.TraceRun1420
import Unified.Joint104.TraceRun1424
import Unified.Joint104.TraceRun1428
import Unified.Joint104.TraceRun1432
import Unified.Joint104.TraceRun1436
import Unified.Joint104.TraceRun1440
import Unified.Joint104.TraceRun1444
import Unified.Joint104.TraceRun1448
import Unified.Joint104.TraceRun1452
import Unified.Joint104.TraceRun1456
import Unified.Joint104.TraceRun1460
import Unified.Joint104.TraceRun1464
import Unified.Joint104.TraceRun1468
import Unified.Joint104.TraceRun1472
import Unified.Joint104.TraceRun1476
import Unified.Joint104.TraceRun1480
import Unified.Joint104.TraceRun1484
import Unified.Joint104.TraceRun1488
import Unified.Joint104.TraceRun1492
import Unified.Joint104.TraceRun1496
import Unified.Joint104.TraceRun1500
import Unified.Joint104.TraceRun1504
import Unified.Joint104.TraceRun1508
import Unified.Joint104.TraceRun1512
import Unified.Joint104.TraceRun1516
import Unified.Joint104.TraceRun1520
import Unified.Joint104.TraceRun1524
import Unified.Joint104.TraceRun1528
import Unified.Joint104.TraceRun1532

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page11 : Aligned Joint104.Angular.Entries11 Angular.bounds11 :=
  realize (chain (chain (chain (chain (chain run1408 run1412) (chain run1416 run1420)) (chain (chain run1424 run1428) (chain run1432 run1436))) (chain (chain (chain run1440 run1444) (chain run1448 run1452)) (chain (chain run1456 run1460) (chain run1464 run1468)))) (chain (chain (chain (chain run1472 run1476) (chain run1480 run1484)) (chain (chain run1488 run1492) (chain run1496 run1500))) (chain (chain (chain run1504 run1508) (chain run1512 run1516)) (chain (chain run1520 run1524) (chain run1528 run1532))))) rfl rfl
#print axioms page11
end Joint104.Literal.AngularCompletion
