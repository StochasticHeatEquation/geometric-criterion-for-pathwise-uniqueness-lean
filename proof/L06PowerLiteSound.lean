import L06PowerLiteExp
import G04TangentBase
noncomputable section
namespace L18Link19.Direct.L06PowerLite
open Joint104 Joint104.Literal Joint104.Literal.Fixed Joint104.Literal.Catalogue
open Unified.Theory07
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
theorem power_sound : TangentProof.PowerSound := by
  intro a b z x y ha hb hz
  by_cases hl : Trans.legal a.lo ∧ Trans.legal a.hi
  · rw [Power.power?,if_pos hl,Power.exp?] at hz
    split at hz
    · next hg =>
      have ez := Option.some.inj hz
      subst z
      have hx : 0 < x := TangentProof.mem_pos ha hl.1.1
      have hlog := old_logGrid ha hl.1.1
      have hprod := hlog.mul hb
      rw [Real.rpow_def_of_pos hx]
      exact expGrid_mem hprod
    · next hg => contradiction
  · rw [Power.power?,if_neg hl] at hz
    contradiction
#print axioms power_sound
#check power_sound
end L18Link19.Direct.L06PowerLite
