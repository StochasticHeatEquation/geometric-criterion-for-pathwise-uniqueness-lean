import L18A26Four
import G04CatalogArcF2

namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open Theory01.Usage Theory01.Framing CertBoxes Literal.Selection

structure PowerEnergy : Prop where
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

theorem five_from_history (h : PowerEnergy) : CatalogRest :=
  four_from_history ⟨CatalogArc.arc_all, h.power, h.energy⟩

theorem exact_two : CatalogRest ↔ PowerEnergy :=
  ⟨fun h => ⟨h.power, h.energy⟩, five_from_history⟩

#print axioms five_from_history
#print axioms exact_two
end L18Link19.Direct

namespace L18Link19.Delivery
open SHEUnified.R1

theorem consume_power_energy (b : Application ∧ MatrixPass V19Receipt.table)
    (h : Direct.PowerEnergy) : Full :=
  consume_catalog b (Direct.five_from_history h)

#check @consume_power_energy
#print axioms consume_power_energy
end L18Link19.Delivery
