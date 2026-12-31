import L18A20Port
import L18A20StreamOrigin

namespace L18Link19
theorem extract (a : Joint104.Acceptance) : Evidence :=
  ⟨a.decoded,a.dimensions,a.matrices,a.streams,a.residuals⟩

theorem apply_evidence {P : Prop} (a : Joint104.Acceptance) (k : Evidence → P) : P := k (extract a)

#print axioms extract
#print axioms apply_evidence
end L18Link19
