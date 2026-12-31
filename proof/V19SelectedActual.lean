import V19SelectedInputs
import Unified.Joint104.FiveTests

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Unified.Local19 SHEUnified.R1
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512

def projectTable (a : Acceptance) : Selection := ⟨a.parameters,a.amplitudes,a.strictTable⟩

theorem equality : projectTable joint104 = selected := rfl

theorem strict_from_record : original.Strict table :=
  strict (projectTable joint104)

theorem matrix_of_acceptance {L : Legendre19} (h : Interpret L) : MatrixPass table :=
  matrix_of_selection (projectTable joint104) h

theorem stream_identity (d : Theory01.Usage.Data) (hd : d ∈ payload.data) :
    joint104.streams d hd = Dual.streamValid d hd := rfl

theorem consumed {start q : ℕ} {raw : List (List ℕ)}
    {i : Fin 55} (e : start+q = i.val) (v : Fin 22) (x : Fin 13)
    (b : Fin 19) (k : Fin 20) (h : Control.Consumed start q raw) :
    ∃ row word, raw[k.val]? = some row ∧ row[x.val*19+b.val]? = some word ∧
      ControlPack.decode word (22*q+v.val) = table i v x b k * 2^174 := by
  obtain ⟨_,_,_,_,_,c,_⟩ := h v x b k
  exact cell e v x b k c


#print axioms equality
#print axioms strict_from_record
#print axioms stream_identity
#print axioms matrix_of_acceptance
#print axioms consumed
end V19Receipt
