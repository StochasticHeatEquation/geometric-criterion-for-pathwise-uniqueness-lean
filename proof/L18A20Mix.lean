import L18A20ScalarPort
import L18A20Parse
import L18A20Row
import L18A20Same

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
open MeasureTheory SHEUnified.Group24
open CertTree CertConversion CertLiteral SHEUnified.R1
open Unified.Theory07 (Density)
open L29Dual (P Valid)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


namespace Direct
theorem at_box (a : Evidence) (c : ScalarControls) (i : Fin 35) :
    ScalarRecord i.val (decodedBox a i) :=
  c.controls _ _ (decoded_at a i)
#print axioms at_box
end Direct
end L18Link19
end
