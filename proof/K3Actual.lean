import K3Density
import K3AppScalar

noncomputable section
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal
open Unified.Local19 Unified.Local19.AbsorptionSign
namespace SHEUnified.K3.Version

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} {α γ δ b : ℝ}
    {μ : FiniteMeasure ℝ} {f : AbsorptionSign.Test}

/-- The two fields come from the right states under the original law.
All fixed-time statements pass to one common dominated law. -/
theorem pair_states {X : Fin 2 → Paths.Process Ω} {u : Fin 2 → Paths.Field Ω}
    (path : ∀ i, Paths.PathData P F α μ (X i) (u i))
    (hq : Q ≪ P) (hb : 0 ≤ b) (hd : 0 < δ) :
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i,
      Measurable (Function.uncurry (U i)) ∧
      ∀ t ∈ T, ∀ᵐ ω ∂Q, (X i (b+δ*t).toNNReal ω : Measure ℝ) =
        Paths.densityMeasure (fun y => U i ω (t,y)) := by
  choose U hm _ hu using fun i => Density.read_states
    (X:=X i) (fun _ => (path i).adapted.measurable) (path i).cadlag b δ
  refine ⟨U,fun i => ⟨hm i,?_⟩⟩
  intro t ht
  obtain ⟨v,_,hv⟩ := (path i).fixed (b+δ*t).toNNReal
    (Real.toNNReal_pos.mpr (add_pos_of_nonneg_of_pos hb (mul_pos hd ht.1)))
  apply hq.ae_le
  filter_upwards [hu i,hv] with ω hw h
  apply hw
  rw [h.2]
  exact withDensity_absolutelyContinuous _ _

theorem state_residual {X : Paths.Process Ω} {U : Ω → Plane → ℝ≥0}
    (mu : Measurable (Function.uncurry U))
    (rep : ∀ t ∈ T, ∀ᵐ ω ∂Q, (X (b+δ*t).toNNReal ω : Measure ℝ) =
      Paths.densityMeasure (fun y => U ω (t,y)))
    {g : Ω → ℝ → ℝ} (mg : Measurable (Function.uncurry g))
    {η : Ω → Source} (me : ∀ t ∈ T, Measurable (fun p : Ω × ℝ => η p.1 (t,p.2)))
    (scalar : ∀ t ∈ T, ∃ v : Ω → ℝ → ℝ≥0,
      Measurable (Function.uncurry v) ∧
      (∀ᵐ ω ∂Q, (X (b+δ*t).toNNReal ω : Measure ℝ) = Paths.densityMeasure (v ω)) ∧
      ∀ᵐ x ∂volume, ∀ᵐ ω ∂Q, (v ω x : ℝ) =
        mild δ γ f (g ω) (fun p => U ω p) (t,x) + η ω (t,x)) :
    ∃ R : Ω → Source, Measurable (Function.uncurry R) ∧
      (∀ ω p, (U ω p : ℝ) = mild δ γ f (g ω) (fun q => U ω q) p + R ω p) ∧
      ∀ t ∈ T, ∀ I : Set ℝ, sizeAt Q I R t = sizeAt Q I η t := by
  let V : Ω → Source := fun ω p => U ω p
  have mv : Measurable (Function.uncurry V) := NNReal.continuous_coe.measurable.comp mu
  refine ⟨residual δ γ f g V,measurable_residual δ γ f mg mv,
    fun ω p => (add_sub_cancel _ _).symm,?_⟩
  intro t ht I
  apply scalar_section_size mg mv (me t ht)
  obtain ⟨v,mv',hv,hs⟩ := scalar t ht
  have mt : Measurable (fun p : Ω × ℝ => U p.1 (t,p.2)) :=
    mu.comp (show Measurable (fun p : Ω × ℝ => (p.1,t,p.2)) by fun_prop)
  have eq : ∀ᵐ x ∂volume, ∀ᵐ ω ∂Q, U ω (t,x) = v ω x := by
    apply (Measure.ae_ae_comm (p := fun ω x => U ω (t,x) = v ω x)
      (measurableSet_eq_fun mt mv')).mp
    filter_upwards [rep t ht,hv] with ω hw hx
    have h₁ : Measurable (fun x => U ω (t,x)) := mt.comp (measurable_const.prodMk measurable_id)
    have h₂ : Measurable (v ω) := mv'.comp (measurable_const.prodMk measurable_id)
    have eq' := (withDensity_eq_iff_of_sigmaFinite h₁.coe_nnreal_ennreal.aemeasurable
      h₂.coe_nnreal_ennreal.aemeasurable).mp (hw.symm.trans hx)
    filter_upwards [eq'] with x he using ENNReal.coe_injective he
  filter_upwards [eq,hs] with x he h
  filter_upwards [he,h] with ω hw hx
  exact (congrArg NNReal.toReal hw).trans hx

#print axioms pair_states
#print axioms state_residual
end SHEUnified.K3.Version