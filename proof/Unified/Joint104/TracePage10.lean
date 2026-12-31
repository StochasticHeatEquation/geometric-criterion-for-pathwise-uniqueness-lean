import Unified.Joint104.TraceRun1280
import Unified.Joint104.TraceRun1284
import Unified.Joint104.TraceRun1288
import Unified.Joint104.TraceRun1292
import Unified.Joint104.TraceRun1296
import Unified.Joint104.TraceRun1300
import Unified.Joint104.TraceRun1304
import Unified.Joint104.TraceRun1308
import Unified.Joint104.TraceRun1312
import Unified.Joint104.TraceRun1316
import Unified.Joint104.TraceRun1320
import Unified.Joint104.TraceRun1324
import Unified.Joint104.TraceRun1328
import Unified.Joint104.TraceRun1332
import Unified.Joint104.TraceRun1336
import Unified.Joint104.TraceRun1340
import Unified.Joint104.TraceRun1344
import Unified.Joint104.TraceRun1348
import Unified.Joint104.TraceRun1352
import Unified.Joint104.TraceRun1356
import Unified.Joint104.TraceRun1360
import Unified.Joint104.TraceRun1364
import Unified.Joint104.TraceRun1368
import Unified.Joint104.TraceRun1372
import Unified.Joint104.TraceRun1376
import Unified.Joint104.TraceRun1380
import Unified.Joint104.TraceRun1384
import Unified.Joint104.TraceRun1388
import Unified.Joint104.TraceRun1392
import Unified.Joint104.TraceRun1396
import Unified.Joint104.TraceRun1400
import Unified.Joint104.TraceRun1404

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page10 : Aligned Joint104.Angular.Entries10 Angular.bounds10 :=
  realize (chain (chain (chain (chain (chain run1280 run1284) (chain run1288 run1292)) (chain (chain run1296 run1300) (chain run1304 run1308))) (chain (chain (chain run1312 run1316) (chain run1320 run1324)) (chain (chain run1328 run1332) (chain run1336 run1340)))) (chain (chain (chain (chain run1344 run1348) (chain run1352 run1356)) (chain (chain run1360 run1364) (chain run1368 run1372))) (chain (chain (chain run1376 run1380) (chain run1384 run1388)) (chain (chain run1392 run1396) (chain run1400 run1404))))) rfl rfl
#print axioms page10
end Joint104.Literal.AngularCompletion
