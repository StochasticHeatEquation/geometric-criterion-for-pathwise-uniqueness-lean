import L18A21Endpoint
import OldAngleUnconditional

noncomputable section
namespace L18Link19.Direct
open Joint104 Theory01.Usage Theory01.Framing
open L29Grid.OldAngleSemantic
open L29Grid.OldAngleSemantic.OldCacheLift
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem endpoint_all (k : Pair) (x : Angular.Entry) (h : Base.OperandAt k x) : atEndpoint x := by
  obtain ⟨_,i,r,e,_,_,_,rel,ev⟩ := h
  obtain ⟨g,f,hg⟩ := GuardBridge.Actual.of_evaluated ev
  have endp := actual_old_endpoint rel hg
  rw [← GuardBridge.Actual.key_eq rel hg.family,← GuardBridge.Actual.angle_eq rel,
    ← GuardBridge.Actual.epsilon_eq rel] at endp
  unfold atEndpoint
  simp only [converted,key,hg.family]
  exact endp

theorem all_positions (i : ℕ) (hi : i < 2426) :
    ∃ x, Angular.entries[i]? = some x ∧ atEndpoint x := by
  obtain ⟨r,x,e,g,f,_,hx,_,hr,_,hg,h⟩ := actual_endpoints_at_position i hi
  refine ⟨x,hx,?_⟩
  rw [← GuardBridge.Actual.key_eq hr hg.family,← GuardBridge.Actual.angle_eq hr,
    ← GuardBridge.Actual.epsilon_eq hr] at h
  unfold atEndpoint
  simp only [converted,key,hg.family]
  exact h

theorem old_rows (plain : PlainRows) (shift : TangentRows) : RowInputs :=
  ⟨endpoint_all,plain,shift⟩

#print axioms endpoint_all
#print axioms all_positions
#print axioms old_rows
end L18Link19.Direct
end
