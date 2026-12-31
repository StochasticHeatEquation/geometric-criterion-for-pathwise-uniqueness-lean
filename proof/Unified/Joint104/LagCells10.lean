import Unified.Joint104.LagEval
import Unified.Joint104.Reduce10

-- Upstream/Cardinals10
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card10_0 : shortLag 10 lag10 0 90 = true := by decide +kernel
theorem card10_90 : shortLag 10 lag10 90 90 = true := by decide +kernel
theorem card10_180 : shortLag 10 lag10 180 90 = true := by decide +kernel
theorem card10_270 : shortLag 10 lag10 270 90 = true := by decide +kernel
theorem card10_360 : shortLag 10 lag10 360 90 = true := by decide +kernel
theorem card10_450 : shortLag 10 lag10 450 90 = true := by decide +kernel
theorem card10_540 : shortLag 10 lag10 540 90 = true := by decide +kernel
theorem card10_630 : shortLag 10 lag10 630 90 = true := by decide +kernel
theorem card10_720 : shortLag 10 lag10 720 90 = true := by decide +kernel
theorem card10_810 : shortLag 10 lag10 810 90 = true := by decide +kernel
theorem card10_900 : shortLag 10 lag10 900 90 = true := by decide +kernel
theorem card10_990 : shortLag 10 lag10 990 90 = true := by decide +kernel
theorem card10_1080 : shortLag 10 lag10 1080 90 = true := by decide +kernel
theorem card10_1170 : shortLag 10 lag10 1170 90 = true := by decide +kernel
theorem card10_1260 : shortLag 10 lag10 1260 90 = true := by decide +kernel
theorem card10_1350 : shortLag 10 lag10 1350 90 = true := by decide +kernel
theorem card10_1440 : shortLag 10 lag10 1440 90 = true := by decide +kernel
theorem card10_1530 : shortLag 10 lag10 1530 90 = true := by decide +kernel
theorem card10_1620 : shortLag 10 lag10 1620 90 = true := by decide +kernel
theorem cardWhole10 : LagPart 10 lag10 0 1710 :=
  (joinLag (lagPart card10_0) (joinLag (lagPart card10_90) (joinLag (lagPart card10_180) (joinLag (lagPart card10_270) (joinLag (lagPart card10_360) (joinLag (lagPart card10_450) (joinLag (lagPart card10_540) (joinLag (lagPart card10_630) (joinLag (lagPart card10_720) (joinLag (lagPart card10_810) (joinLag (lagPart card10_900) (joinLag (lagPart card10_990) (joinLag (lagPart card10_1080) (joinLag (lagPart card10_1170) (joinLag (lagPart card10_1260) (joinLag (lagPart card10_1350) (joinLag (lagPart card10_1440) (joinLag (lagPart card10_1530) (lagPart card10_1620)))))))))))))))))))
theorem earlyCardinal10 : LagComputed 10 lag10 :=
  finishLag lagOk10.1 (by decide +kernel) cardWhole10
#print axioms earlyCardinal10
end Joint104.Literal.Upstream
