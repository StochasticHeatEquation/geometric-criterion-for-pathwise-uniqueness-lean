import L18A26Three
import CatalogEntropyAll

namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open Theory01.Usage Theory01.Framing CertBoxes Literal.Selection

structure ArcPowerEnergy : Prop where
  arc : FixedClaim Arc.includeRow Arc.lower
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

theorem four_from_history (h : ArcPowerEnergy) : CatalogRest :=
  three_from_history ⟨h.arc, catalog_entropy, h.power, h.energy⟩

theorem exact_three : CatalogRest ↔ ArcPowerEnergy :=
  ⟨fun h => ⟨h.arc, h.power, h.energy⟩, four_from_history⟩

#print axioms four_from_history
#print axioms exact_three
end L18Link19.Direct

namespace L18Link19.Delivery
open SHEUnified.R1

theorem consume_catalog_rows (b : Application ∧ MatrixPass V19Receipt.table)
    (h : Direct.ArcPowerEnergy) : Full :=
  consume_catalog b (Direct.four_from_history h)

#check @consume_catalog_rows
#print axioms consume_catalog_rows
end L18Link19.Delivery
