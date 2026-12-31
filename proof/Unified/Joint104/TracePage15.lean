import Unified.Joint104.TraceRun1920
import Unified.Joint104.TraceRun1924
import Unified.Joint104.TraceRun1928
import Unified.Joint104.TraceRun1932
import Unified.Joint104.TraceRun1936
import Unified.Joint104.TraceRun1940
import Unified.Joint104.TraceRun1944
import Unified.Joint104.TraceRun1948
import Unified.Joint104.TraceRun1952
import Unified.Joint104.TraceRun1956
import Unified.Joint104.TraceRun1960
import Unified.Joint104.TraceRun1964
import Unified.Joint104.TraceRun1968
import Unified.Joint104.TraceRun1972
import Unified.Joint104.TraceRun1976
import Unified.Joint104.TraceRun1980
import Unified.Joint104.TraceRun1984
import Unified.Joint104.TraceRun1988
import Unified.Joint104.TraceRun1992
import Unified.Joint104.TraceRun1996
import Unified.Joint104.TraceRun2000
import Unified.Joint104.TraceRun2004
import Unified.Joint104.TraceRun2008
import Unified.Joint104.TraceRun2012
import Unified.Joint104.TraceRun2016
import Unified.Joint104.TraceRun2020
import Unified.Joint104.TraceRun2024
import Unified.Joint104.TraceRun2028
import Unified.Joint104.TraceRun2032
import Unified.Joint104.TraceRun2036
import Unified.Joint104.TraceRun2040
import Unified.Joint104.TraceRun2044

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem page15 : Aligned Joint104.Angular.Entries15 Angular.bounds15 :=
  realize (chain (chain (chain (chain (chain run1920 run1924) (chain run1928 run1932)) (chain (chain run1936 run1940) (chain run1944 run1948))) (chain (chain (chain run1952 run1956) (chain run1960 run1964)) (chain (chain run1968 run1972) (chain run1976 run1980)))) (chain (chain (chain (chain run1984 run1988) (chain run1992 run1996)) (chain (chain run2000 run2004) (chain run2008 run2012))) (chain (chain (chain run2016 run2020) (chain run2024 run2028)) (chain (chain run2032 run2036) (chain run2040 run2044))))) rfl rfl
#print axioms page15
end Joint104.Literal.AngularCompletion
