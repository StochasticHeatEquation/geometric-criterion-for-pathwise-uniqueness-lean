import Unified.Joint104.DualReplay
import Unified.Joint104.StreamShape
import Unified.Joint104.TerminalRows
import Unified.Joint104.AllZero

namespace Joint104.Dual
open Theory01.Usage

def MarkerAt (d : Data) (i : Nat) :=
  ∃ drop r rest state,
    before (base d.box) d ((visits d).take i) (script (leaves d.box)) none =
      some (Instr.row drop r :: rest,state) ∧ Strict r

def DualAt (d : Data) (i : Nat) (v : Visit) :=
  ∃ program drop r m,
    before (base d.box) d ((visits d).take i) (script (leaves d.box)) none =
      some (program,some (drop,r)) ∧ Strict r ∧
    payload.bands[v.event.arg]? = some m ∧ m.Valid ∧
    (∀ w ∈ v.event.pairs, Resolved d m w) ∧
    Difference d m drop r v.event.pairs = residual d m drop r v.event.pairs ∧
    Literal.Affine (bandInterval v.event.arg m) (residual d m drop r v.event.pairs) ∧
    Throughout m (residual d m drop r v.event.pairs)

structure Stream (d : Data) : Prop where
  length : d.panels.length = 56
  order : Parameter.ExactOrder d (leaves d.box)
  trees : ∀ es ∈ d.panels, Runs (payload.bands.map projectEnds) [.parameter] es
  layers : ∀ l ∈ leaves d.box, Literal.Lanes.Result l
  coverage : VerifiedTrace (base d.box) d (script (leaves d.box)) none (visits d)
  markers : ∀ i v, (visits d)[i]? = some v → v.event.tag = 7 → MarkerAt d i
  residuals : ∀ i v, (visits d)[i]? = some v → v.event.tag = 8 → DualAt d i v

theorem streamValid (d : Data) (hd : d ∈ payload.data) : Stream d := by
  refine ⟨(locations certified).2.2 d hd,Parameter.streamOrder d hd,traversal d hd,
    fun _ hl => terminalRows hl,(allVerified d hd).2,?_,fun _ _ hv ht => resolvedReplay hd hv ht⟩
  intro i v hv ht
  obtain ⟨program,state,rest,next,reach,_,_,ob⟩ :=
    locate (allVerified d hd).2 (by simp [Safe]) hv
  obtain ⟨drop,r,hp,_,neg⟩ := ob.1 ht
  rw [hp] at reach
  exact ⟨drop,r,rest,state,reach,neg⟩

theorem fromRecord :
    Certified payload ∧ (∀ d ∈ payload.data, Stream d) ∧
    ∀ i < 35, ∃ b r l x, Bernstein.rows[i]? = some x ∧ Literal.boxes[i]? = some b ∧
      Literal.Local.inputs[i]? = some r ∧ (leaves b.id)[0]? = some l ∧
      Control.ZeroVerified x r b l ∧ Literal.Lanes.Result l := by
  refine ⟨certified,streamValid,?_⟩
  intro i hi
  obtain ⟨b,r,l,x,hx,hb,hr,hl,h⟩ := Control.panelZero i hi
  exact ⟨b,r,l,x,hx,hb,hr,hl,h,terminalRows (List.mem_of_getElem? hl)⟩

#print axioms streamValid
#print axioms fromRecord
end Joint104.Dual
