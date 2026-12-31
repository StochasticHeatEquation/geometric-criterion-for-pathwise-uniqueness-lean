import Old104ConcreteFinalDot
import L18A21RawZero

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open Literal CertDot
open Unified.Local19
def ampCoeff (a k : Fin 22) := CertConversion.column
    (fun j : Fin 22 => (1-Real.cos (angle 22 j))/2) k a.val

theorem read_amplitude {cfg : Nonzero.Config} (conv : Nonzero.Converts cfg)
    (a : Fin 22) (ys : List ℕ)
    (hy : (Cardinal.encoded (Cardinal.computed (Cardinal.nodes 22)))[a.val]? = some ys)
    (k : Fin 22) :
    Holds ⟨((ys[k.val]?.getD 0:ℕ):ℤ)-2^244,cfg.e⟩ (ampCoeff a k) ∧
    |((ys[k.val]?.getD 0:ℕ):ℤ)-2^244| ≤ cfg.ma := by
  have h := Old104Adapter.old_amp_weight cfg conv a k
  unfold Nonzero.Converts at conv
  dsimp only at conv
  obtain ⟨hw,_,_⟩ := conv
  rw [hw,hy,Option.getD_some] at h
  exact h

#print CertConversion.convert3
#print CertConversion.convert2
#print positivePanel
#print convertRow
#print ControlPack.maximum
#print ControlPack.converted
#print Nonzero.Converts
#print ControlPack.configCharges

#print axioms read_amplitude
end L18Link19
end
