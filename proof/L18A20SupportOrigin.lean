import L18A20Support
import L18A20Frozen

namespace L18Link19
theorem get_support (a : Joint104.Acceptance) : Support := ⟨a.support⟩
theorem frozen_support : Support := get_support Joint104.joint104
#print axioms get_support
#print axioms frozen_support
end L18Link19
