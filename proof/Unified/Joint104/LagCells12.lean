import Unified.Joint104.LagEval
import Unified.Joint104.Reduce12

-- Upstream/Cardinals12
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card12_0 : shortLag 12 lag12 0 90 = true := by decide +kernel
theorem card12_90 : shortLag 12 lag12 90 90 = true := by decide +kernel
theorem card12_180 : shortLag 12 lag12 180 90 = true := by decide +kernel
theorem card12_270 : shortLag 12 lag12 270 90 = true := by decide +kernel
theorem card12_360 : shortLag 12 lag12 360 90 = true := by decide +kernel
theorem card12_450 : shortLag 12 lag12 450 90 = true := by decide +kernel
theorem card12_540 : shortLag 12 lag12 540 90 = true := by decide +kernel
theorem card12_630 : shortLag 12 lag12 630 90 = true := by decide +kernel
theorem card12_720 : shortLag 12 lag12 720 90 = true := by decide +kernel
theorem card12_810 : shortLag 12 lag12 810 90 = true := by decide +kernel
theorem card12_900 : shortLag 12 lag12 900 90 = true := by decide +kernel
theorem card12_990 : shortLag 12 lag12 990 90 = true := by decide +kernel
theorem card12_1080 : shortLag 12 lag12 1080 90 = true := by decide +kernel
theorem card12_1170 : shortLag 12 lag12 1170 90 = true := by decide +kernel
theorem card12_1260 : shortLag 12 lag12 1260 90 = true := by decide +kernel
theorem card12_1350 : shortLag 12 lag12 1350 90 = true := by decide +kernel
theorem card12_1440 : shortLag 12 lag12 1440 90 = true := by decide +kernel
theorem card12_1530 : shortLag 12 lag12 1530 90 = true := by decide +kernel
theorem card12_1620 : shortLag 12 lag12 1620 90 = true := by decide +kernel
theorem cardWhole12 : LagPart 12 lag12 0 1710 :=
  (joinLag (lagPart card12_0) (joinLag (lagPart card12_90) (joinLag (lagPart card12_180) (joinLag (lagPart card12_270) (joinLag (lagPart card12_360) (joinLag (lagPart card12_450) (joinLag (lagPart card12_540) (joinLag (lagPart card12_630) (joinLag (lagPart card12_720) (joinLag (lagPart card12_810) (joinLag (lagPart card12_900) (joinLag (lagPart card12_990) (joinLag (lagPart card12_1080) (joinLag (lagPart card12_1170) (joinLag (lagPart card12_1260) (joinLag (lagPart card12_1350) (joinLag (lagPart card12_1440) (joinLag (lagPart card12_1530) (lagPart card12_1620)))))))))))))))))))
theorem earlyCardinal12 : LagComputed 12 lag12 :=
  finishLag lagOk12.1 (by decide +kernel) cardWhole12
#print axioms earlyCardinal12
end Joint104.Literal.Upstream
