import CatalogEnergyPlan
import CatalogEnergyFormula
import G04EnergySharp
import L18A21Caps

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07 SHEUnified.Group24
open CertBoxes
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
attribute [local irreducible] Energy.perturb Energy.sharpS Energy.sharpM Energy.valid Energy.unit Fixed.add Fixed.neg Fixed.mul Fixed.divide Fixed.divInt

theorem energy_perturb_row {l u b : ℕ} {w : Energy.Witness} (h : Energy.valid b w)
    {r : Energy.Args} (hr : EnergyArgsSound l u r)
    (hg : 0<r.2.2.2.1.lo ∧ 0<(mul (point 2) (add one (neg r.1))).lo) :
    HasRow ((l:ℝ)/1000) ((u:ℝ)/1000) (fun j =>
      (Energy.perturb (Energy.sharpS (Forms.percent b)) (Energy.sharpM (Forms.percent b) w.2.2) r j).lo) := by
  obtain ⟨hb,hS,hM⟩ := energy_sharp_mem h
  rcases r with ⟨y,hgt,k,v,a,c⟩
  obtain ⟨Y,U,A,hY,hY',hA,hy,hh,hk,hks,hv,ha,hc⟩ := hr
  have hU := TangentProof.mem_pos hv hg.1
  refine ⟨perturbRow ((b:ℝ)/100) ((l:ℝ)/1000) ((u:ℝ)/1000) Y U A,
    evalRow (perturbRow ((b:ℝ)/100) ((l:ℝ)/1000) ((u:ℝ)/1000) Y U A),
    Rule.pert ((b:ℝ)/100) Y U A hb hY hY' hU hA hks,fun _=>rfl,?_⟩
  intro j
  apply lower_real (a:=Energy.perturb (Energy.sharpS (Forms.percent b)) (Energy.sharpM (Forms.percent b) w.2.2) (y,hgt,k,v,a,c) j)
  rw [Energy.perturb]
  rw [← energy_perturb_formula_eq]
  unfold energyPerturbFormula
  dsimp only
  let η := add one (neg y)
  let τ := divide y v
  have heta := one_ok.sub hy
  have htau := hy.quot hv hg.1
  have htwoEta := two_ok.mul heta
  have he := energy_unit_mem j 0
  have ht := energy_unit_mem j 1
  have hu2 := energy_unit_mem j 2
  have hu5 := energy_unit_mem j 5
  have hu6 := energy_unit_mem j 6
  have hu8 := energy_unit_mem j 8
  have hu9 := energy_unit_mem j 9
  have hu13 := energy_unit_mem j 13
  have hbb := (hu13.sub ((two_ok.mul hv).mul ht)).add ((hv.mul hv).mul he)
  have hz := ((he.sub ((two_ok.mul htau).mul ht)).add ((htau.mul htau).mul hu2)).add
    (((htau.mul htau).mul hbb).quot htwoEta hg.2)
  have hf := ((((two_ok.mul heta).sub (heta.mul heta)).mul hu6).sub
    (((two_ok.mul heta).mul htau).mul hu8)).sub (hM.mul hz)
  have hf := hf.sub (hS.mul hu5)
  have h1 := (hk.mul ht).sub (((hk.sub hh).mul hv).mul he)
  have h2 := (ha.mul h1).sub (hc.mul hu9)
  have h3 := ((hS.mul phi_ok).mul h2)
  exact hf.add h3

#print axioms energy_perturb_formula_eq
#print axioms energy_perturb_row
end L18Link19.Direct
end
