import CatalogEnergyPerturb
import CatalogPowerAll
import G04CatalogArcF2

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07 SHEUnified.Group24
open CertBoxes
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
attribute [local irreducible] Energy.column Energy.flatten Energy.schedule Energy.atBox Energy.perturb Energy.sharp Energy.sharpM Energy.sharpS Energy.arcs

theorem catalog_energy : ∀ i c, Selected i c → 888 ≤ (Base.spec c).choice →
    ∀ w, Power.atBox (Base.spec c).box = some w →
      888 + Power.size w ≤ (Base.spec c).choice →
      ∀ p, Energy.atBox (Base.spec c).box = some p →
      ∀ col, Energy.column Energy.arcs p ((Base.spec c).choice-(888+Power.size w)) = some col →
        AtRow i (fun j => (col j).lo) := by
  intro i c sel hk w hw hsize p hp col hcol
  let k := (Base.spec c).choice-(888+Power.size w)
  have hp' := selected_energy_plan sel hp
  change Energy.column Energy.arcs p k = some col at hcol
  rw [Energy.column] at hcol
  change (((Energy.flatten p)[k]?).bind fun br =>
    (Energy.arcs.lookup br.1).bind fun w =>
      let x := Forms.percent br.1
      let s := Energy.sharpS x
      let m := Energy.sharpM x w.2.2
      match br.2 with
      | none => some (Energy.sharp s m)
      | some args => ((if 0<args.2.2.2.1.lo ∧ 0<(mul (point 2) (add one (neg args.1))).lo then some () else none : Option Unit).bind
        fun _ => some (Energy.perturb s m args))) = some col at hcol
  rw [Option.bind_eq_some_iff] at hcol
  obtain ⟨br,hbr,hcol⟩ := hcol
  rcases br with ⟨b,r⟩
  rw [Option.bind_eq_some_iff] at hcol
  obtain ⟨aw,haw,hcol⟩ := hcol
  have hvalid := energy_arc_valid haw
  cases r with
  | none =>
    have he : (Energy.sharp (Energy.sharpS (Forms.percent b)) (Energy.sharpM (Forms.percent b) aw.2.2)) = col :=
      Option.some.inj hcol
    subst col
    exact energy_sharp_row hvalid
  | some r =>
    rw [Option.bind_eq_some_iff] at hcol
    obtain ⟨v,hg,hcol⟩ := hcol
    have hguard : 0<r.2.2.2.1.lo ∧ 0<(mul (point 2) (add one (neg r.1))).lo := by
      split at hg
      · assumption
      · contradiction
    have hc : (Energy.perturb (Energy.sharpS (Forms.percent b)) (Energy.sharpM (Forms.percent b) aw.2.2) r)=col :=
      Option.some.inj hcol
    subst col
    have hr := energy_flatten_sound hp' (List.mem_of_getElem? hbr)
    exact energy_perturb_row hvalid hr hguard

theorem catalog_rest_actual : CatalogRest :=
  ⟨catalog_forms,CatalogSupplement.supplement_all,catalog_heat,CatalogArc.arc_all,
    catalog_entropy,catalog_power,catalog_energy⟩

#print axioms catalog_energy
#print axioms catalog_rest_actual
#check catalog_rest_actual
end L18Link19.Direct
end
