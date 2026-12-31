import Unified.Joint104.LagEval
import Unified.Joint104.Reduce19

-- Upstream/Cardinals19
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card19_0 : shortLag 19 lag19 0 90 = true := by decide +kernel
theorem card19_90 : shortLag 19 lag19 90 90 = true := by decide +kernel
theorem card19_180 : shortLag 19 lag19 180 90 = true := by decide +kernel
theorem card19_270 : shortLag 19 lag19 270 90 = true := by decide +kernel
theorem card19_360 : shortLag 19 lag19 360 90 = true := by decide +kernel
theorem card19_450 : shortLag 19 lag19 450 90 = true := by decide +kernel
theorem card19_540 : shortLag 19 lag19 540 90 = true := by decide +kernel
theorem card19_630 : shortLag 19 lag19 630 90 = true := by decide +kernel
theorem card19_720 : shortLag 19 lag19 720 90 = true := by decide +kernel
theorem card19_810 : shortLag 19 lag19 810 90 = true := by decide +kernel
theorem card19_900 : shortLag 19 lag19 900 90 = true := by decide +kernel
theorem card19_990 : shortLag 19 lag19 990 90 = true := by decide +kernel
theorem card19_1080 : shortLag 19 lag19 1080 90 = true := by decide +kernel
theorem card19_1170 : shortLag 19 lag19 1170 90 = true := by decide +kernel
theorem card19_1260 : shortLag 19 lag19 1260 90 = true := by decide +kernel
theorem card19_1350 : shortLag 19 lag19 1350 90 = true := by decide +kernel
theorem card19_1440 : shortLag 19 lag19 1440 90 = true := by decide +kernel
theorem card19_1530 : shortLag 19 lag19 1530 90 = true := by decide +kernel
theorem card19_1620 : shortLag 19 lag19 1620 90 = true := by decide +kernel
theorem cardWhole19 : LagPart 19 lag19 0 1710 :=
  (joinLag (lagPart card19_0) (joinLag (lagPart card19_90) (joinLag (lagPart card19_180) (joinLag (lagPart card19_270) (joinLag (lagPart card19_360) (joinLag (lagPart card19_450) (joinLag (lagPart card19_540) (joinLag (lagPart card19_630) (joinLag (lagPart card19_720) (joinLag (lagPart card19_810) (joinLag (lagPart card19_900) (joinLag (lagPart card19_990) (joinLag (lagPart card19_1080) (joinLag (lagPart card19_1170) (joinLag (lagPart card19_1260) (joinLag (lagPart card19_1350) (joinLag (lagPart card19_1440) (joinLag (lagPart card19_1530) (lagPart card19_1620)))))))))))))))))))
theorem earlyCardinal19 : LagComputed 19 lag19 :=
  finishLag lagOk19.1 (by decide +kernel) cardWhole19
#print axioms earlyCardinal19
end Joint104.Literal.Upstream
