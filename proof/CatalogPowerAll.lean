import CatalogPowerRetain
import L18A21Caps

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07
open CertBoxes
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] Power.column Power.single Power.mixed Power.compute Power.retain


theorem catalog_power_single {q p X : ℝ} {r : I×I}
    (hX : 0<X) (hf : L29Rows.finite X q p)
    (hx : Mem r.1 X) (hc : Mem r.2 (L29Rows.cost X q p)) :
    HasRow q p (fun j => (Power.single r j).lo) := by
  apply by_expand (Rule.p1 (q:=q) (p:=p) X hX hf)
  intro j
  apply lower_real
  rw [Power.single]
  by_cases hj5 : j.val=5
  · have ej : j=(5:Fin 19) := Fin.ext hj5
    subst j
    try simp only [ite_eq_left rfl]
    convert (one_ok.neg) using 1 <;> first | rfl | (norm_num [unit] <;> ring_nf <;> simp)
  by_cases hj15 : j.val=15
  · have ej : j=(15:Fin 19) := Fin.ext hj15
    subst j
    try simp only [ite_eq_right (by decide : (15:ℕ) ≠ 5),ite_eq_left rfl]
    convert (phi_ok.mul hx) using 1 <;> first | rfl | (norm_num [unit] <;> ring_nf <;> simp)
  by_cases hj1 : j.val=1
  · have ej : j=(1:Fin 19) := Fin.ext hj1
    subst j
    try simp only [ite_eq_right (by decide : (1:ℕ) ≠ 5),ite_eq_right (by decide : (1:ℕ) ≠ 15),ite_eq_left rfl]
    convert (phi_ok.mul hc.neg) using 1 <;> first | rfl | (norm_num [unit] <;> ring_nf <;> simp)
  simp only [ite_eq_right hj5,ite_eq_right hj15,ite_eq_right hj1]
  convert (phi_ok.mul (point_ok 0)) using 1
  simp only [unit,show j ≠ (5:Fin 19) from fun e => hj5 (congrArg Fin.val e),show j ≠ (15:Fin 19) from fun e => hj15 (congrArg Fin.val e),show j ≠ (1:Fin 19) from fun e => hj1 (congrArg Fin.val e),ite_false,Int.cast_zero]; ring

theorem catalog_power_mixed {q p X Z : ℝ} {r t : I×I}
    (hX : 0<X) (hZ : 0<Z) (hf : L29Rows.finite X q p) (hg : L29Rows.finite Z q p)
    (hx : Mem r.1 X) (hc : Mem r.2 (L29Rows.cost X q p))
    (hz : Mem t.1 Z) (hd : Mem t.2 (L29Rows.cost Z q p)) :
    HasRow q p (fun j => (Power.mixed r t j).lo) := by
  apply by_expand (Rule.p2 (q:=q) (p:=p) X Z hX hZ hf hg)
  intro j
  apply lower_real
  rw [Power.mixed]
  by_cases hj5 : j.val=5
  · have ej : j=(5:Fin 19) := Fin.ext hj5
    subst j
    try simp only [ite_eq_left rfl]
    convert (one_ok.neg) using 1 <;> first | rfl | (norm_num [unit] <;> ring_nf <;> simp)
  by_cases hj13 : j.val=13
  · have ej : j=(13:Fin 19) := Fin.ext hj13
    subst j
    try simp only [ite_eq_right (by decide : (13:ℕ) ≠ 5),ite_eq_left rfl]
    convert (phi_ok.mul (hx.sub hz)) using 1 <;> first | rfl | (norm_num [unit] <;> ring_nf <;> simp)
  by_cases hj12 : j.val=12
  · have ej : j=(12:Fin 19) := Fin.ext hj12
    subst j
    try simp only [ite_eq_right (by decide : (12:ℕ) ≠ 5),ite_eq_right (by decide : (12:ℕ) ≠ 13),ite_eq_left rfl]
    convert (phi_ok.mul (hd.sub hc)) using 1 <;> first | rfl | (norm_num [unit] <;> ring_nf <;> simp)
  by_cases hj15 : j.val=15
  · have ej : j=(15:Fin 19) := Fin.ext hj15
    subst j
    try simp only [ite_eq_right (by decide : (15:ℕ) ≠ 5),ite_eq_right (by decide : (15:ℕ) ≠ 13),ite_eq_right (by decide : (15:ℕ) ≠ 12),ite_eq_left rfl]
    convert (phi_ok.mul hz) using 1 <;> first | rfl | (norm_num [unit] <;> ring_nf <;> simp)
  by_cases hj1 : j.val=1
  · have ej : j=(1:Fin 19) := Fin.ext hj1
    subst j
    try simp only [ite_eq_right (by decide : (1:ℕ) ≠ 5),ite_eq_right (by decide : (1:ℕ) ≠ 13),ite_eq_right (by decide : (1:ℕ) ≠ 12),ite_eq_right (by decide : (1:ℕ) ≠ 15),ite_eq_left rfl]
    convert (phi_ok.mul hd.neg) using 1 <;> first | rfl | (norm_num [unit] <;> ring_nf <;> simp)
  simp only [ite_eq_right hj5,ite_eq_right hj13,ite_eq_right hj12,ite_eq_right hj15,ite_eq_right hj1]
  convert (phi_ok.mul (point_ok 0)) using 1
  simp only [unit,show j ≠ (5:Fin 19) from fun e => hj5 (congrArg Fin.val e),show j ≠ (13:Fin 19) from fun e => hj13 (congrArg Fin.val e),show j ≠ (12:Fin 19) from fun e => hj12 (congrArg Fin.val e),show j ≠ (15:Fin 19) from fun e => hj15 (congrArg Fin.val e),show j ≠ (1:Fin 19) from fun e => hj1 (congrArg Fin.val e),ite_false,Int.cast_zero]; ring

theorem catalog_power : ∀ i c, Selected i c → 888 ≤ (Base.spec c).choice →
    ∀ w, Power.atBox (Base.spec c).box = some w →
      (Base.spec c).choice < 888 + Power.size w →
      ∀ col, Power.column w ((Base.spec c).choice-888) = some col →
        AtRow i (fun j => (col j).lo) := by
  intro i c sel hk w hw hsize col hcol
  obtain ⟨ha,hb,hc⟩ := compute_retained (selected_power_window sel hw)
  let k := (Base.spec c).choice-888
  change Power.column w k = some col at hcol
  rw [Power.column] at hcol
  by_cases h : k < w.1.length
  · change (if k<w.1.length then (w.1[k]?).bind (fun r => some (Power.single r)) else _) = some col at hcol
    rw [if_pos h,Option.bind_eq_some_iff] at hcol
    obtain ⟨r,hr,hrc⟩ := hcol
    have he := Option.some.inj hrc
    subst col
    obtain ⟨T,hT,hf,ht,hct⟩ := retained_power ha (List.mem_of_getElem? hr)
    exact catalog_power_single hT hf ht hct
  · let n := k-w.1.length
    let d := w.2.2.length
    change (if k < w.1.length then _ else
      ((if 0<d then some () else none : Option Unit).bind fun _ =>
        (w.2.1[n/d]?).bind fun x => (w.2.2[n%d]?).bind fun y => some (Power.mixed x y))) = some col at hcol
    rw [if_neg h] at hcol
    simp only [Option.bind_eq_some_iff] at hcol
    obtain ⟨_,_,x,hx,y,hy,hxy⟩ := hcol
    have he := Option.some.inj hxy
    subst col
    obtain ⟨X,hX,hf,hxt,hxc⟩ := retained_power hb (List.mem_of_getElem? hx)
    obtain ⟨Z,hZ,hg,hyt,hyc⟩ := retained_power hc (List.mem_of_getElem? hy)
    exact catalog_power_mixed hX hZ hf hg hxt hxc hyt hyc

#print axioms catalog_power_single
#print axioms catalog_power_mixed
#print axioms catalog_power
end L18Link19.Direct
end
