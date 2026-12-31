import L18A25Assembly
import CatalogFormsAll
import G04CatalogSuppTail
import CatalogHeatAll

namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open Theory01.Usage Theory01.Framing CertBoxes Literal.Selection

structure LastRows26 : Prop where
  arc : FixedClaim Arc.includeRow Arc.lower
  entropy : ∀ i c, Selected i c → 767 ≤ (Base.spec c).choice →
    (Base.spec c).choice < 888 → AtRow i (Entropy.lower (Base.spec c))
  power : ∀ i c, Selected i c → 888 ≤ (Base.spec c).choice →
    ∀ w, Power.atBox (Base.spec c).box = some w →
      (Base.spec c).choice < 888 + Power.size w →
      ∀ col, Power.column w ((Base.spec c).choice-888) = some col →
        AtRow i (fun j => (col j).lo)
  energy : ∀ i c, Selected i c → 888 ≤ (Base.spec c).choice →
    ∀ w, Power.atBox (Base.spec c).box = some w →
      888 + Power.size w ≤ (Base.spec c).choice →
      ∀ p, Energy.atBox (Base.spec c).box = some p →
      ∀ col, Energy.column Energy.arcs p ((Base.spec c).choice-(888+Power.size w)) = some col →
        AtRow i (fun j => (col j).lo)

theorem three_from_history (h : LastRows26) : CatalogRest :=
  ⟨catalog_forms, CatalogSupplement.supplement_all, catalog_heat,
    h.arc, h.entropy, h.power, h.energy⟩

theorem exact_remaining : CatalogRest ↔ LastRows26 :=
  ⟨fun h => ⟨h.arc, h.entropy, h.power, h.energy⟩, three_from_history⟩

#print axioms three_from_history
#print axioms exact_remaining
end L18Link19.Direct

namespace L18Link19.Delivery
open SHEUnified.R1

theorem consume_four (b : Application ∧ MatrixPass V19Receipt.table)
    (h : Direct.LastRows26) : Full :=
  consume_catalog b (Direct.three_from_history h)

#check @consume_four
#print axioms consume_four
end L18Link19.Delivery
