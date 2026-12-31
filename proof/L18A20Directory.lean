import L18A20Band
import L18A20Port

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

def rawBand (a : Evidence) (k : Fin 67) : Joint104.Band :=
  payload.bands[k.val]'(by rw [a.dimensions.1]; exact k.isLt)

theorem raw_at (a : Evidence) (k : Fin 67) :
    payload.bands[k.val]? = some (rawBand a k) :=
  List.getElem?_eq_getElem (by rw [a.dimensions.1]; exact k.isLt)

theorem valid_at (a : Evidence) (k : Fin 67) : (rawBand a k).Valid := by
  obtain ⟨m,h,hv,_⟩ := a.matrices k.val k.isLt
  rw [raw_at] at h
  exact (Option.some.inj h).symm ▸ hv

def bands19 (a : Evidence) :=
  List.ofFn fun k : Fin 67 => mkBand (rawBand a k) (valid_at a k)

def bandAddr (a : Evidence) (k : Fin 67) : Fin (bands19 a).length :=
  ⟨k.val, by rw [bands19, List.length_ofFn]; exact k.isLt⟩

theorem band_at (a : Evidence) (k : Fin 67) :
    (bands19 a).get (bandAddr a k) = mkBand (rawBand a k) (valid_at a k) := by
  unfold bandAddr bands19
  rw [List.get_eq_getElem, List.getElem_ofFn]

#print axioms raw_at
#print axioms valid_at
#print axioms band_at
end L18Link19
end
