import Unified.Local16.AncestorReader14
import Unified.Local16.RegBoundsActual
import Unified.Local16.GapHeat

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

def readState (f : Reader E) (μ : FM) (t : ℝ≥0) (z : E) : FM :=
  (f (μ,z)).val t

theorem readState_meas (hf : Measurable f) (μ : FM) (t : ℝ≥0) :
    Measurable (readState f μ t) :=
  ((measurable_pi_apply t).comp measurable_subtypeVal).comp
    (hf.comp (measurable_const.prodMk measurable_id))

theorem read_mean_transfer {X : Paths.Process Ω} {μ : FM}
    (hf : Measurable f) {N : Ω → E} (hN : MeasurePreserving N P ρ)
    {t : ℝ≥0} (hX : Measurable (X t)) (he : ∀ᵐ w ∂P, readState f μ t (N w) = X t w) :
    meanMeasure ρ (readState f μ t) = meanMeasure P (X t) := by
  ext A hA
  have m1 : Measurable (fun z : E => (readState f μ t z : Measure ℝ)) :=
    measurable_subtypeVal.comp (readState_meas hf μ t)
  have m2 : Measurable (fun w : Ω => (X t w : Measure ℝ)) :=
    measurable_subtypeVal.comp hX
  have mA : Measurable (fun z : E => (readState f μ t z : Measure ℝ) A) :=
    (Measure.measurable_coe hA).comp m1
  rw [meanMeasure,meanMeasure,Measure.bind_apply hA m1.aemeasurable,
    Measure.bind_apply hA m2.aemeasurable,← hN.map_eq,lintegral_map mA hN.measurable]
  exact lintegral_congr_ae (he.mono fun w h => congrArg
    (fun μ : FM => μ.toMeasure A) h)

def ReaderHeat (ρ : Measure E) (f : Reader E) : Prop :=
  ∀ μ : FM, ∀ t : ℝ≥0, 0 < t →
    meanMeasure ρ (readState f μ t) = diffuse (t:ℝ) μ.toMeasure

theorem white_reader_heat {γ : ℝ} {b : Fixed 2} (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Laws WhiteData} [IsMarkovKernel K]
    {f : Reader WhiteData} (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) :
    ReaderHeat ρ f := by
  intro μ t ht
  obtain ⟨S,hc,W,X,u,x⟩ := white_source b h μ
  obtain ⟨hp,he⟩ := white_original (b:=b) x hf
  have hl := (white_regularized_bounds x (le_refl μ.mass)).1.heat.law t ht
  rw [read_mean_transfer hf.measurable hp hl.1 (he.mono fun _ hw => hw t)]
  exact hl.2.trans (RegularizedBounds.density_law μ (NNReal.coe_pos.mpr ht)).symm

theorem marked_reader_heat {γ : ℝ} (δ : Stable.Index) {b : Fixed δ.val}
    (h : RootAux.Admissible δ.val γ) {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) :
    ReaderHeat ρ f := by
  intro μ t ht
  obtain ⟨S,hc,D,X,u,x⟩ := marked_source δ b h μ
  obtain ⟨hp,he⟩ := marked_original_map (b:=b) x hf
  have hl := (marked_regularized_bounds x (le_refl μ.mass)).1.heat.law t ht
  rw [read_mean_transfer hf.measurable hp hl.1 (he.mono fun _ hw => hw t)]
  exact hl.2.trans (RegularizedBounds.density_law μ (NNReal.coe_pos.mpr ht)).symm

/-- Exact heat mean of the actual common-reader ordered gap. The pair
uses a single noise sample in both reader evaluations. -/
theorem reader_gap_heat (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    (t : ℝ≥0) (ht : 0 < t) :
    meanMeasure ρ (fun z => gap (readPair f p z t)) =
      diffuse (t:ℝ) (gap p).toMeasure := by
  have m1 := readState_meas hf.measurable p.1 t
  have m2 := readState_meas hf.measurable p.2 t
  have mg : Measurable (fun z => gap (readPair f p z t)) :=
    gap_meas.comp (m1.prodMk m2)
  have he : meanMeasure ρ (readState f p.2 t) =
      meanMeasure ρ (fun z => gap (readPair f p z t)) + meanMeasure ρ (readState f p.1 t) := by
    apply mean_add_gap m2 m1 mg
    filter_upwards [hf.ordered p.1 p.2 ho] with z hz
    have hg := congrArg FiniteMeasure.toMeasure
      (gap_add (readPair f p z t) (hz t))
    rw [FiniteMeasure.toMeasure_add,add_comm] at hg
    exact hg.symm
  rw [hh p.2 t ht,hh p.1 t ht] at he
  have hstart : p.2.toMeasure = (gap p).toMeasure + p.1.toMeasure := by
    have hg := congrArg FiniteMeasure.toMeasure (gap_add p ho)
    rw [FiniteMeasure.toMeasure_add,add_comm] at hg
    exact hg.symm
  have hdiff : diffuse (t:ℝ) p.2.toMeasure =
      diffuse (t:ℝ) (gap p).toMeasure + diffuse (t:ℝ) p.1.toMeasure := by
    rw [hstart,diffuse_add]
  rw [hdiff] at he
  have eq := congrArg (fun μ : Measure ℝ => μ - diffuse (t:ℝ) p.1.toMeasure) he
  simp only [Measure.add_sub_cancel] at eq
  exact eq.symm

/-- Exact random-input restart, with a measurable shift of the very same
noise. All exceptional sets for deterministic starts are handled by Fubini. -/
theorem random_reader_restart (hf : Measurable f)
    {V : Ω → FM} {N : Ω → E} (hV : Measurable V)
    (hN : MeasurePreserving N P ρ) (hi : IndepFun V N P)
    (r : ℝ≥0) (g : E → E) (hg : Measurable g)
    (h : ∀ μ : FM, ∀ᵐ z ∂ρ,
      tail r (f (μ,z)) = f ((f (μ,z)).val r,g z)) :
    ∀ᵐ w ∂P, tail r (f (V w,N w)) = f ((f (V w,N w)).val r,g (N w)) := by
  have hm : Measurable (fun z : FM × E => (f z).val r) :=
    ((measurable_pi_apply r).comp measurable_subtypeVal).comp hf
  have hs : MeasurableSet {z : FM × E |
      tail r (f z) = f ((f z).val r,g z.2)} :=
    measurableSet_eq_fun ((meas_tail r).comp hf) (hf.comp (hm.prodMk (hg.comp measurable_snd)))
  have hprod : ∀ᵐ z ∂(P.map V).prod ρ, tail r (f z) = f ((f z).val r,g z.2) := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    exact ae_of_all _ h
  have hmap := hi.map_prod_eq_prod_map_map hV.aemeasurable hN.measurable.aemeasurable
  rw [hN.map_eq] at hmap
  rw [← hmap] at hprod
  exact (ae_map_iff (hV.prodMk hN.measurable).aemeasurable hs).mp hprod

#print axioms read_mean_transfer
#print axioms white_reader_heat
#print axioms marked_reader_heat
#print axioms reader_gap_heat
#print axioms random_reader_restart
end Unified.Local16.Ancestor14
