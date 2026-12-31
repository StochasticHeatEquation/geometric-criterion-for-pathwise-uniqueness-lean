import Unified.Local16.AncestorReaderHeat14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω S T E E' : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace E']
  {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure E} [IsProbabilityMeasure ρ]

/-- The whole accumulated finite history may be retained. If its new
tuple, for every deterministic history/start, is independent of the
next shared future, Fubini gives the claim for random starts as well. -/
theorem history_indep {V : Ω → S} {N : Ω → E} (hv : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P)
    (ψ : S × E → T) (hψ : Measurable ψ) (g : E → E') (hg : Measurable g)
    (hsection : ∀ v : S, IndepFun (fun z => ψ (v,z)) g ρ) :
    IndepFun (fun w => (V w,ψ (V w,N w))) (g ∘ N) P := by
  let R := P.map V
  let L : S × E → S × T := fun z => (z.1,ψ z)
  let J : S × E → E' := fun z => g z.2
  have hL : Measurable L := measurable_fst.prodMk hψ
  have hJ : Measurable J := hg.comp measurable_snd
  have hVN : Measurable (fun w => (V w,N w)) := hv.prodMk hN.measurable
  have hmap : P.map (fun w => (V w,N w)) = R.prod ρ := by
    rw [hi.map_prod_eq_prod_map_map hv.aemeasurable hN.measurable.aemeasurable,hN.map_eq]
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have mA := hL hA
  have mB := hJ hB
  have eA : P ((fun w => (V w,ψ (V w,N w))) ⁻¹' A) = (R.prod ρ) (L ⁻¹' A) := by
    rw [← hmap,Measure.map_apply hVN mA]
    rfl
  have eB : P ((g ∘ N) ⁻¹' B) = ρ (g ⁻¹' B) := by
    rw [← hN.map_eq,Measure.map_apply hN.measurable (hg hB)]
    rfl
  have eAB : P (((fun w => (V w,ψ (V w,N w))) ⁻¹' A) ∩ ((g ∘ N) ⁻¹' B)) =
      (R.prod ρ) ((L ⁻¹' A) ∩ (J ⁻¹' B)) := by
    rw [← hmap,Measure.map_apply hVN (mA.inter mB)]
    rfl
  rw [eAB,eA,eB,Measure.prod_apply (mA.inter mB),Measure.prod_apply mA,← lintegral_mul_const' _ _ (measure_ne_top ρ _)]
  apply lintegral_congr
  intro v
  let Av : Set T := (fun t => (v,t)) ⁻¹' A
  have hAv : MeasurableSet Av := measurable_prodMk_left hA
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp (hsection v)) Av B hAv hB

/-- Random-start product integration for a nonnegative jointly measurable
payoff. This is not a pointwise rerandomization of the two paths. -/
theorem history_lintegral {V : Ω → S} {N : Ω → E} (hv : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P)
    (q : S × E → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ w, q (V w,N w) ∂P) = ∫⁻ w, ∫⁻ z, q (V w,z) ∂ρ ∂P := by
  have hmap : P.map (fun w => (V w,N w)) = (P.map V).prod ρ := by
    rw [hi.map_prod_eq_prod_map_map hv.aemeasurable hN.measurable.aemeasurable,hN.map_eq]
  have hinner : Measurable (fun v : S => ∫⁻ z, q (v,z) ∂ρ) :=
    Measurable.lintegral_prod_right (f:=fun v z => q (v,z)) hq
  rw [← lintegral_map hq (hv.prodMk hN.measurable),hmap,
    lintegral_prod _ hq.aemeasurable,lintegral_map hinner hv]

#print axioms history_indep
#print axioms history_lintegral
end Unified.Local16.Ancestor14
