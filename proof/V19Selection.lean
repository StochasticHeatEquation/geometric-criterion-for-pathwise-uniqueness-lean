import Unified.Joint104.TableGuard
import V19ChosenTable

noncomputable section
namespace V19Receipt
open Joint104
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

/-- These are the three table fields of the historical conjunction.
    The narrow consumer can import just the original table modules.
    Equality to the actual projected receipt is checked separately. -/
structure Selection : Prop where
  parameters : ∀ l < 507, ∀ j < 247, Literal.Upstream.RightOrigin l j (Product.wInterval l j)
  amplitudes : ∀ i < 55, ∀ v < 22, ∀ k < 20, ∀ l < 507, ∃ p s,
    Product.panels[i]? = some p ∧ p.slices[v*20+k]? = some s ∧ Product.HFactor i v k l p s
  strictTable : ∀ i v x b k, Product.TestAt i v x b k

theorem selected : Selection := by
  refine ⟨Product.parameters,?_,Product.strictTable⟩
  intro i hi v hv k hk l hl
  obtain ⟨p,hp,_,_,s,_,_,_,_,hs,_⟩ := Product.everyValue ⟨i,hi⟩ ⟨v,hv⟩ 0 0 ⟨k,hk⟩
  exact ⟨p,s,hp,hs,Product.hFactor hk hs (Product.origins i p hp v l hv hl)⟩

#print axioms selected
end V19Receipt
