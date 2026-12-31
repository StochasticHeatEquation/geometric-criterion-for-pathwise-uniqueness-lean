import L18A20ScalarPort
import L18A20Support

namespace L18Link19
open Joint104

/-- The exact stream proof terms used by the five-test constructor.
    No call to an evaluator or a finite search. -/
theorem streams_direct : Evidence := by
  refine ⟨certified,locations certified,matrixAt certified,Dual.streamValid,?_⟩
  intro d hd i v hv tag
  obtain ⟨program,drop,r,m,reach,neg,get,ok,all,t⟩ := Dual.resolvedReplay hd hv tag
  exact ⟨program,drop,r,m,reach,neg,get,ok,fun w hw => Dual.byWeight (all w hw),
    t.1,t.2.1,t.2.2,Dual.overInterval ok t.2.1⟩

theorem support_direct : Support := ⟨Base.everyVerified⟩

#print axioms streams_direct
#print axioms support_direct
end L18Link19
