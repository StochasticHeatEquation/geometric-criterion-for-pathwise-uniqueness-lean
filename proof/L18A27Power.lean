import L18A26Five
import CatalogPowerAll

namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open Theory01.Usage Theory01.Framing CertBoxes Literal.Selection

def EnergyRows : Prop :=
  ∀ i c, Selected i c → 888 ≤ (Base.spec c).choice →
    ∀ w, Power.atBox (Base.spec c).box = some w →
      888 + Power.size w ≤ (Base.spec c).choice →
      ∀ p, Energy.atBox (Base.spec c).box = some p →
      ∀ col, Energy.column Energy.arcs p ((Base.spec c).choice-(888+Power.size w)) = some col →
        AtRow i (fun j => (col j).lo)

theorem six_from_history (h : EnergyRows) : CatalogRest :=
  five_from_history ⟨catalog_power, h⟩

theorem exact_last : CatalogRest ↔ EnergyRows :=
  ⟨fun h => h.energy, six_from_history⟩

#print EnergyRows
#print axioms six_from_history
#print axioms exact_last
end L18Link19.Direct

namespace L18Link19.Delivery
open SHEUnified.R1

theorem consume_energy (b : Application ∧ MatrixPass V19Receipt.table)
    (h : Direct.EnergyRows) : Full :=
  consume_power_energy b ⟨Direct.catalog_power, h⟩

#check @consume_energy
#print axioms consume_energy
end L18Link19.Delivery
