import Unified.Joint104.BasisBlock0
import Unified.Joint104.BasisBlock5
import Unified.Joint104.BasisBlock10
import Unified.Joint104.BasisBlock15
import Unified.Joint104.BasisBlock20
import Unified.Joint104.BasisBlock25
import Unified.Joint104.BasisBlock30
import Unified.Joint104.BasisBlock35
import Unified.Joint104.BasisBlock40
import Unified.Joint104.BasisBlock45
import Unified.Joint104.BasisBlock50

namespace Joint104.Literal.ControlPack
noncomputable def vectors := [vector0,vector5,vector10,vector15,vector20,vector25,vector30,vector35,vector40,vector45,vector50]
theorem everyBasis (b : Nat) (hb : b < 11) :
    ∃ v, vectors[b]? = some v ∧ sourceBasis (b*5) v := by
  have h : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨
      b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨vector0,rfl,basis0⟩
  · exact ⟨vector5,rfl,basis5⟩
  · exact ⟨vector10,rfl,basis10⟩
  · exact ⟨vector15,rfl,basis15⟩
  · exact ⟨vector20,rfl,basis20⟩
  · exact ⟨vector25,rfl,basis25⟩
  · exact ⟨vector30,rfl,basis30⟩
  · exact ⟨vector35,rfl,basis35⟩
  · exact ⟨vector40,rfl,basis40⟩
  · exact ⟨vector45,rfl,basis45⟩
  · exact ⟨vector50,rfl,basis50⟩
#print axioms everyBasis
end Joint104.Literal.ControlPack
