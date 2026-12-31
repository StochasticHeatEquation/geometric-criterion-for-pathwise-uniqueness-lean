import Unified.Joint104.FinalMax
import Unified.Joint104.RightFactors

namespace Joint104.Product
open Literal Literal.Fixed Literal.Upstream Literal.Block
set_option maxRecDepth 65536
set_option maxHeartbeats 90000000

theorem wIntervalAt {l j w} (h : RightOrigin l j w) : w = wInterval l j := by
  unfold RightOrigin at h
  unfold wInterval
  by_cases lt : l < 32
  · rw [ite_eq_left lt] at h ⊢
    obtain ⟨xs,hx,_,_,_,_,t,_⟩ := h
    simp only [hx,Option.getD_some,t]
  · rw [ite_eq_right lt] at h ⊢
    obtain ⟨p,d,hp,hd,a⟩ := h
    simp only [hp,hd,Option.getD_some]
    exact a.2

/-- The interval used in the final error formula is the one obtained from
the 1710-row reduction or from the indicated direct quadrature sample. -/
theorem parameters (l : Nat) (hl : l < 507) (j : Nat) (hj : j < 247) :
    RightOrigin l j (wInterval l j) := by
  obtain ⟨_,_,_,_,_,h⟩ := rightFactor l j hl hj
  rw [←wIntervalAt h]
  exact h

#print axioms wIntervalAt
#print axioms parameters
end Joint104.Product
