import G04CatalogArcBase
import Unified.Joint104.EnergyArcs

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07 SHEUnified.Group24
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
set_option exponentiation.threshold 1024
attribute [local irreducible] Energy.arcs Energy.valid Arc.LegalSteps Arc.result
  Fixed.add Fixed.neg Fixed.mul Fixed.divide Fixed.divInt Fixed.point Forms.percent

theorem energy_lookup_mem {α : Type} {l : List (Nat × α)} {b : ℕ} {w : α}
    (h : l.lookup b = some w) : (b,w) ∈ l := by
  obtain ⟨l₁,l₂,e,_⟩ := List.lookup_eq_some_iff.mp h
  rw [e]
  exact List.mem_append_right _ List.mem_cons_self

theorem energy_arc_valid {b : ℕ} {w : Energy.Witness} (h : Energy.arcs.lookup b = some w) :
    Energy.valid b w := by
  have hm : (b,w) ∈ Energy.arcs := energy_lookup_mem h
  exact Energy.sharp_ok.2 (b,w) hm

theorem energy_atan_mem {b : ℕ} {w : Energy.Witness} (h : Energy.valid b w) :
    Mem w.2.2 (arctan ((b:ℝ)/100)) := by
  rw [Energy.valid] at h
  obtain ⟨hb,hl,hden,hL,hU,he,hm⟩ := h
  have hx : Mem (Forms.percent b) ((b:ℝ)/100) := by
    simpa only [Int.cast_natCast] using mem_pc (b:ℤ)
  have hLmem := CatalogArc.result_mem hL
  have hUmem := CatalogArc.result_mem hU
  rw [he]
  change (((Arc.result (Forms.percent b).lo w.1).lo:ℤ):ℝ)/2^224 ≤ arctan ((b:ℝ)/100) ∧
     arctan ((b:ℝ)/100) ≤ (((Arc.result (Forms.percent b).hi w.2.1).hi:ℤ):ℝ)/2^224
  exact ⟨hLmem.1.trans (Real.arctan_mono hx.1), (Real.arctan_mono hx.2).trans hUmem.2⟩

#print axioms energy_arc_valid
#print axioms energy_atan_mem
end L18Link19.Direct
end
