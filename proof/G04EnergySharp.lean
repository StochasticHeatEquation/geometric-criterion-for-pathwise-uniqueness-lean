import G04EnergyWitness

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07 SHEUnified.Group24
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option exponentiation.threshold 1024
attribute [local irreducible] Energy.arcs Energy.valid Arc.LegalSteps Arc.result
  Fixed.add Fixed.neg Fixed.mul Fixed.divide Fixed.divInt Fixed.point Forms.percent

theorem energy_sharp_mem {b : ℕ} {w : Energy.Witness} (h : Energy.valid b w) :
    0 < (b:ℝ)/100 ∧ Mem (Energy.sharpS (Forms.percent b)) (testS ((b:ℝ)/100)) ∧
      Mem (Energy.sharpM (Forms.percent b) w.2.2) (testM ((b:ℝ)/100)) := by
  let x := Forms.percent b
  let B : ℝ := (b:ℝ)/100
  have hx : Mem x B := by simpa only [Int.cast_natCast] using mem_pc (b:ℤ)
  have θ := energy_atan_mem h
  rw [Energy.valid] at h
  obtain ⟨hb,hl,hd,_,_,_,hm⟩ := h
  have hB : 0 < B := lt_of_lt_of_le (div_pos (by exact_mod_cast hb) (by positivity)) (lower_real hx)
  have hden := one_ok.add (hx.mul hx)
  have hs := (two_ok.quot CatalogSupplement.l_mem hl).quot hden hd
  have hnum := (hx.mul hx).quot hden hd
  have hden2 := one_ok.add ((pi_ok.sub θ).quot hx hb)
  have hM := hnum.quot hden2 hm
  refine ⟨hB,?_,?_⟩
  · change Mem (Energy.sharpS x) (testS B)
    unfold Energy.sharpS testS
    rw [pow_two]
    exact hs
  · change Mem (Energy.sharpM x w.2.2) (testM B)
    unfold Energy.sharpM testM
    rw [pow_two]
    exact hM

theorem energy_unit_mem (j k : Fin 19) :
    Mem (Energy.unit k.val j.val) (slot k 1 j) := by
  by_cases h : k=j
  · subst k
    rw [Energy.unit,slot,if_pos rfl,if_pos rfl]
    exact one_ok
  · have h' : k.val≠j.val := fun e => h (Fin.ext e)
    rw [Energy.unit,slot,if_neg h',if_neg h]
    simpa only [Int.cast_zero] using point_ok 0

theorem slot_mul (j k : Fin 19) (c : ℝ) : slot k c j = c*slot k 1 j := by
  unfold slot
  split <;> simp

theorem energy_sharp_row {q p : ℝ} {b : ℕ} {w : Energy.Witness} (h : Energy.valid b w) :
    HasRow q p (fun j => (Energy.sharp (Energy.sharpS (Forms.percent b))
      (Energy.sharpM (Forms.percent b) w.2.2) j).lo) := by
  obtain ⟨hb,hs,hm⟩ := energy_sharp_mem h
  refine ⟨energyRow ((b:ℝ)/100),evalRow (energyRow ((b:ℝ)/100)),Rule.sharp _ hb,fun _ => rfl,?_⟩
  intro j
  apply lower_real
  rw [Energy.sharp]
  have h := ((energy_unit_mem j 6).sub (hs.mul (energy_unit_mem j 5))).sub
    (hm.mul (energy_unit_mem j 0))
  unfold energyRow
  rw [slot_mul j 5 (testS ((b:ℝ)/100)),slot_mul j 0 (testM ((b:ℝ)/100))]
  exact h

#print axioms energy_sharp_mem
#print axioms energy_unit_mem
#print axioms energy_sharp_row
end L18Link19.Direct
end
