import Unified.Local16.AncestorLabels14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open SHEClosed.Actual.Tight.Series (measure_order_closed)

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

/-- The actual common reader evaluated at two ordered random starts. The
independent future is the same random noise in both coordinates. -/
def readPair (f : Reader E) (v : FM × FM) (z : E) (t : ℝ≥0) : FM × FM :=
  ((f (v.1,z)).val t,(f (v.2,z)).val t)

theorem readPair_meas (hf : Measurable f) (t : ℝ≥0) :
    Measurable (fun z : (FM × FM) × E => readPair f z.1 z.2 t) := by
  have hm : Measurable (fun x : Cad => x.val t) :=
    (measurable_pi_apply t).comp measurable_subtypeVal
  exact (hm.comp (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
    (hm.comp (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

theorem reader_random_order (hf : RepresentsFamily sol ρ K f)
    {V : Ω → FM × FM} {N : Ω → E} (hv : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P)
    (ho : ∀ᵐ w ∂P, (V w).1.toMeasure ≤ (V w).2.toMeasure) :
    ∀ᵐ w ∂P, Dom (f ((V w).1,N w)).val (f ((V w).2,N w)).val := by
  let A : Set ((FM × FM) × E) :=
    {z | Dom (f (z.1.1,z.2)).val (f (z.1.2,z.2)).val}
  have hA : MeasurableSet A := by
    exact ((hf.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (hf.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) dom_meas
  have hord : ∀ᵐ v ∂P.map V, v.1.toMeasure ≤ v.2.toMeasure :=
    (ae_map_iff hv.aemeasurable measure_order_closed.measurableSet).mpr ho
  have hprod : ∀ᵐ z ∂(P.map V).prod ρ, z ∈ A := by
    apply (Measure.ae_prod_iff_ae_ae hA).mpr
    filter_upwards [hord] with v hvo
    exact hf.ordered v.1 v.2 hvo
  have hmap : P.map (fun w => (V w,N w)) = (P.map V).prod ρ := by
    rw [hi.map_prod_eq_prod_map_map hv.aemeasurable hN.measurable.aemeasurable,hN.map_eq]
  rw [← hmap] at hprod
  exact (ae_map_iff (hv.prodMk hN.measurable).aemeasurable hA).mp hprod

/-- Inserting between the actual random states, with one and the same
fresh future realization for the lower, inserted and upper path. -/
theorem split_reader_order (hf : RepresentsFamily sol ρ K f)
    {V : Ω → FM × FM} {N : Ω → E} (hv : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P)
    (ho : ∀ᵐ w ∂P, (V w).1.toMeasure ≤ (V w).2.toMeasure)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∀ᵐ w ∂P, ∀ t,
      ((f ((V w).1,N w)).val t).toMeasure ≤ ((f (middle B (V w),N w)).val t).toMeasure ∧
      ((f (middle B (V w),N w)).val t).toMeasure ≤ ((f ((V w).2,N w)).val t).toMeasure := by
  let lo : FM × FM → FM × FM := fun v => (v.1,middle B v)
  let up : FM × FM → FM × FM := fun v => (middle B v,v.2)
  have hlo : Measurable lo := measurable_fst.prodMk (middle_meas hB)
  have hup : Measurable up := (middle_meas hB).prodMk measurable_snd
  have hloord : ∀ᵐ w ∂P, (lo (V w)).1.toMeasure ≤ (lo (V w)).2.toMeasure := by
    filter_upwards [ho] with w hw
    exact (middle_order B (V w) hw).1
  have hupord : ∀ᵐ w ∂P, (up (V w)).1.toMeasure ≤ (up (V w)).2.toMeasure := by
    filter_upwards [ho] with w hw
    exact (middle_order B (V w) hw).2
  have h1 := reader_random_order hf (hlo.comp hv) hN
    (hi.comp hlo measurable_id) hloord
  have h2 := reader_random_order hf (hup.comp hv) hN
    (hi.comp hup measurable_id) hupord
  filter_upwards [h1,h2] with w h1w h2w
  exact fun t => ⟨h1w t,h2w t⟩

/-- Exact finite-stage terminal charge conservation on the same realization.
The split time can be any deterministic duration after the current grid point. -/
theorem split_reader_charge (B J : Set ℝ) (ζ m : ℝ)
    (f : Reader E) (v : FM × FM) (z : E) (t : ℝ≥0) :
    edgeWeight J ζ m (readPair f (v.1,middle B v) z t) +
      edgeWeight J ζ m (readPair f (middle B v,v.2) z t) =
    edgeWeight J ζ m (readPair f v z t) := by
  unfold edgeWeight readPair
  simp only
  ring

#print axioms readPair_meas
#print axioms reader_random_order
#print axioms split_reader_order
#print axioms split_reader_charge
end Unified.Local16.Ancestor14
