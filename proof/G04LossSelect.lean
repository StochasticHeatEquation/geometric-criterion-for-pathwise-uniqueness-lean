import G04TangentBase
import Unified.DotTakeover.PowersFull24

noncomputable section
namespace L18Link19.Direct.CatalogLoss
open Joint104 Joint104.Literal Joint104.Literal.Fixed
open SHEUnified.Group24
set_option maxRecDepth 8192
set_option maxHeartbeats 220000
set_option exponentiation.threshold 1024
attribute [local irreducible] Power.young Entropy.upper Fixed.S

theorem loss_selection {i l u : ℕ} {t a : I} (h : Power.loss i l u t = some (some a)) :
    ∃ v w, Power.young i l t = some (some v) ∧ Power.young i u t = some (some w) ∧
      (Entropy.upper v w).hi < 100000*S ∧ Entropy.upper v w = a := by
  change ((Power.young i l t).bind fun v =>
    (Power.young i u t).bind fun w =>
      match v,w with
      | some x,some y => some (if (Entropy.upper x y).hi < 100000*S then some (Entropy.upper x y) else none)
      | _,_ => some none) = some (some a) at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨v,hv,h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨w,hw,h⟩ := h
  cases v with
  | none => cases w <;> simp at h
  | some v =>
    cases w with
    | none => simp at h
    | some w =>
      change some (if (Entropy.upper v w).hi < 100000*S then some (Entropy.upper v w) else none) = some (some a) at h
      by_cases hc : (Entropy.upper v w).hi < 100000*S
      · rw [if_pos hc] at h
        exact ⟨v,w,hv,hw,hc,Option.some.inj (Option.some.inj h)⟩
      · rw [if_neg hc] at h
        simp at h

end L18Link19.Direct.CatalogLoss
end

#print axioms L18Link19.Direct.CatalogLoss.loss_selection
