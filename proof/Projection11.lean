import OnRecord11
import Unified.Theory01.JointRecord
namespace Record11
open Theory01 Theory01.Panel49 Theory01.Sample
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

theorem no_table (t : TableIndex) : ¬ presentField (.table t) := by
  rintro (⟨i,f,hf,e⟩|h)
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hf
    cases r <;> cases e
  · contradiction
theorem no_leaf (t : LeafIndex) : ¬ presentField (.leaf t) := by
  rintro (⟨i,f,hf,e⟩|h)
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hf
    cases r <;> cases e
  · contradiction

def rest := (events.map Prod.snd).tail
def isAmp : Event → Bool
  | .leaf _ | .split _ => false
  | _ => true
theorem panelTail : ∀ e ∈ rest, allowedTail e := by
  have h : rest.all isAmp = true := by decide +kernel
  intro e he
  have g := List.all_eq_true.mp h e he
  cases e <;> simp [allowedTail,isAmp] at *

theorem existing :
    ∃ w : Witness, ValidReferences w ∧ Records w ∧
      ∃ h, w (.stream (validBox 1 (by decide)) (panel (some ⟨48,by decide⟩))) h =
        Event.leaf 0 :: rest := by
  obtain ⟨w,hw,_,_,v,_⟩ := panelWitness
  obtain ⟨h,e⟩ := hw.1
  exact ⟨w,v,hw,h,e⟩

variable {S : Field → Prop} (x : Record S)
def Extends (v : Witness) := ∀ f (h : presentField f), ∃ g : S f, x f g = v f h
theorem actual_stream {v : Witness} (hv : Records v) (he : Extends x v)
    (hl : S (.leaf (useSite.box,useSite.panel,0)))
    (ok : CertStream.Packet → List T → Prop)
    (payload : ok (x (.leaf (useSite.box,useSite.panel,0)) hl) rest) :
    ∃ h, Decode x useSite.box useSite.panel ok 0 (x (.stream useSite.box useSite.panel) h)
      (.panel (x (.leaf (useSite.box,useSite.panel,0)) hl) rest) 1 := by
  obtain ⟨p,hp⟩ := hv.1
  obtain ⟨h,e⟩ := he _ p
  refine ⟨h,?_⟩
  rw [e,hp]
  exact Decode.leaf 0 hl rest panelTail payload
#print axioms no_table
#print axioms no_leaf
#print axioms panelTail
#print axioms existing
#print axioms actual_stream
end Record11
