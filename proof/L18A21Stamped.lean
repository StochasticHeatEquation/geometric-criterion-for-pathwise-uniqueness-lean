import VCPolyLiteral
import L18A21Transfer

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open CertBoxes Old104Bernstein

theorem same_parameters {i : Fin 35} (o : Origin i) :
    o.r = literalInput i ∧ o.row = literalRow i ∧ o.b = literalBox i := by
  have lookup {α : Type} {xs : List α} {j : ℕ} {a : α} (h : xs[j]? = some a)
      (hj : j < xs.length) : a = xs[j] := by
    exact Option.some.inj (h.symm.trans (List.getElem?_eq_getElem hj))
  exact ⟨lookup o.hr _,lookup o.hm _,lookup o.hb _⟩

theorem same_M (i : Fin 35) :
    M (box i) = ((origin i).r.m:ℝ)/(origin i).r.q := by
  rw [(same_parameters (origin i)).1]
  exact literal_M i

theorem stamped_conclusion (table : MatrixPass V19Receipt.table)
    (plain : Direct.PlainRows) (shift : Direct.TangentRows)
    (bound : ∀ i q T, ComesFrom (origin i) q T → majorant i q T) : EndGoal :=
  certified_conclusion table plain shift same_M bound

#print axioms same_parameters
#print axioms same_M
#print axioms stamped_conclusion
end L18Link19
end
