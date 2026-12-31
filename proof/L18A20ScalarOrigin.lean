import L18A20ControlOrigin
import L18A20ScalarPort

namespace L18Link19

theorem narrow (c : Controls) : ScalarControls := by
  refine ⟨?_⟩
  intro i d hd
  obtain ⟨b,r,row,s,l,hb,hr,hrow,id,g,src,first,zero,res,pan,stream⟩ :=
    c.controls i d hd
  exact ⟨b,r,row,s,l,hb,hr,hrow,id,g,src,first,zero,res,
    fun p h k => ⟨(pan p h k).1,(pan p h k).2.1⟩,stream⟩

theorem from_frozen {P : Prop}
    (k : Evidence → Support → ScalarControls → P) : P :=
  consume_same_record (fun a s c => k a s (narrow c))

#print axioms narrow
#print axioms from_frozen
end L18Link19
