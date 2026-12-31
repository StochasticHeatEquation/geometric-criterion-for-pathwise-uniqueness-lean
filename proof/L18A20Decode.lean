import L18A20Ordinary
import L18A20Port
import Unified.Joint104.ReadTable

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed
open CertBoxes CertPaper CertOrdered CertAmp
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

def decodedBox (a : Evidence) (i : Fin 35) : Data :=
  payload.data[i.val]'(by rw [a.dimensions.2.1]; exact i.isLt)

theorem decoded_at (a : Evidence) (i : Fin 35) :
    payload.data[i.val]? = some (decodedBox a i) :=
  List.getElem?_eq_getElem (by rw [a.dimensions.2.1]; exact i.isLt)

theorem in_payload (a : Evidence) (i : Fin 35) :
    decodedBox a i ∈ payload.data := List.mem_of_getElem? (decoded_at a i)

theorem box_id (a : Evidence) (i : Fin 35) :
    (decodedBox a i).box = (CertBoxes.box i.val).id := by
  have hs : ids[i.val]? = some (CertBoxes.box i.val).id := by
    fin_cases i <;> decide
  rw [← a.decoded.catalog.order, List.getElem?_map, decoded_at a i] at hs
  exact Option.some.inj hs

def tab : TableArray ℤ := fun r v x b k =>
  Literal.Table.atIndex (Literal.Table.panels[r.val]?.getD [])
    (Literal.Table.index v.val x.val b.val k.val)

def oldAngle (t : Literal.Angle) : Theory05.Table.Angle :=
  ⟨t.j,t.family,t.n,t.nd,t.a,t.ad,t.s⟩

def key (f : ℕ) : L29Grid.Key :=
  match Angular.family f with
  | none => ⟨0,0,0,0,0⟩
  | some g => ⟨(g.b:ℚ)/g.q,(g.w:ℚ)/g.q,(g.a:ℚ)/g.q,
      (g.b0:ℚ)/g.q,(g.lam:ℚ)/g.q⟩

def tag (f : ℕ) : Bool :=
  match Angular.family f with
  | none => false
  | some g => g.flag == 1

def converted (x : Angular.Entry) : L29Grid.Entry :=
  ⟨oldAngle x.out, key x.out.family, tag x.out.family, (x.eps:ℚ)/x.ed⟩

#print axioms decoded_at
#print axioms in_payload
#print axioms box_id
end L18Link19
end
