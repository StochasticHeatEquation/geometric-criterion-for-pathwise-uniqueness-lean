import Unified.Joint104.TraceRun0512
import Unified.Joint104.TraceRun0516
import Unified.Joint104.TraceRun0520
import Unified.Joint104.TraceRun0524
import Unified.Joint104.TraceRun0528
import Unified.Joint104.TraceRun0532
import Unified.Joint104.TraceRun0536
import Unified.Joint104.TraceRun0540
import Unified.Joint104.TraceRun0544
import Unified.Joint104.TraceRun0548
import Unified.Joint104.TraceRun0552
import Unified.Joint104.TraceRun0556
import Unified.Joint104.TraceRun0560
import Unified.Joint104.TraceRun0564
import Unified.Joint104.TraceRun0568
import Unified.Joint104.TraceRun0572
import Unified.Joint104.TraceRun0576
import Unified.Joint104.TraceRun0580
import Unified.Joint104.TraceRun0584
import Unified.Joint104.TraceRun0588
import Unified.Joint104.TraceRun0592
import Unified.Joint104.TraceRun0596
import Unified.Joint104.TraceRun0600
import Unified.Joint104.TraceRun0604
import Unified.Joint104.TraceRun0608
import Unified.Joint104.TraceRun0612
import Unified.Joint104.TraceRun0616
import Unified.Joint104.TraceRun0620
import Unified.Joint104.TraceRun0624
import Unified.Joint104.TraceRun0628
import Unified.Joint104.TraceRun0632
import Unified.Joint104.TraceRun0636

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page04 : Aligned Joint104.Angular.Entries04 Angular.bounds04 :=
  realize (chain (chain (chain (chain (chain run512 run516) (chain run520 run524)) (chain (chain run528 run532) (chain run536 run540))) (chain (chain (chain run544 run548) (chain run552 run556)) (chain (chain run560 run564) (chain run568 run572)))) (chain (chain (chain (chain run576 run580) (chain run584 run588)) (chain (chain run592 run596) (chain run600 run604))) (chain (chain (chain run608 run612) (chain run616 run620)) (chain (chain run624 run628) (chain run632 run636))))) rfl rfl
#print axioms page04
end Joint104.Literal.AngularCompletion
