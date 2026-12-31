import K3Actual

noncomputable section
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal
open Unified.Local19 Unified.Local19.AbsorptionSign
namespace SHEUnified.K3.Version
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} {α γ δ b : ℝ}
    {μ : FiniteMeasure ℝ} {f : AbsorptionSign.Test}

theorem pair_residual {X : Fin 2 → Paths.Process Ω} {u : Fin 2 → Paths.Field Ω}
    (path : ∀ i, Paths.PathData P F α μ (X i) (u i))
    (hq : Q ≪ P) (hb : 0 ≤ b) (hd : 0 < δ)
    {g : Fin 2 → Ω → ℝ → ℝ} (mg : ∀ i, Measurable (Function.uncurry (g i)))
    {η : Fin 2 → Ω → Source}
    (me : ∀ i, ∀ t ∈ T, Measurable (fun p : Ω × ℝ => η i p.1 (t,p.2))) :
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i,
      Measurable (Function.uncurry (U i)) ∧
      (∀ t ∈ T, ∀ᵐ ω ∂Q, (X i (b+δ*t).toNNReal ω : Measure ℝ) =
        Paths.densityMeasure (fun y => U i ω (t,y))) ∧
      ((∀ t ∈ T, ∀ v : Ω → ℝ → ℝ≥0, (∀ x, Measurable (fun ω => v ω x)) →
        (∀ᵐ ω ∂P, Continuous (v ω) ∧ (X i (b+δ*t).toNNReal ω : Measure ℝ) =
          Paths.densityMeasure (v ω)) →
        ∀ᵐ x ∂volume, ∀ᵐ ω ∂Q, (v ω x : ℝ) =
          mild δ γ f (g i ω) (fun p => U i ω p) (t,x) + η i ω (t,x)) →
      ∃ R : Ω → Source, Measurable (Function.uncurry R) ∧
        (∀ ω p, (U i ω p : ℝ) = mild δ γ f (g i ω) (fun q => U i ω q) p + R ω p) ∧
        ∀ t ∈ T, ∀ I : Set ℝ, sizeAt Q I R t = sizeAt Q I (η i) t) := by
  classical
  obtain ⟨U,hU⟩ := pair_states path hq hb hd
  refine ⟨U,fun i => ⟨(hU i).1,(hU i).2,?_⟩⟩
  intro sc
  apply state_residual (hU i).1 (hU i).2 (mg i) (me i)
  intro t ht
  obtain ⟨v,hv,he⟩ := (path i).fixed (b+δ*t).toNNReal
    (Real.toNNReal_pos.mpr (add_pos_of_nonneg_of_pos hb (mul_pos hd ht.1)))
  obtain ⟨A,hA,hmeas,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let w := fun ω y => if ω ∈ A then (0 : ℝ≥0) else v ω y
  have hc : ∀ ω, Continuous (w ω) := by
    intro ω
    by_cases h : ω ∈ A
    · simp only [w,h,ite_true]
      exact continuous_const
    · simp only [w,h,ite_false]
      exact (show Continuous (v ω) ∧ _ from by_contra fun hn => h (hA hn)).1
  have hm : ∀ y, Measurable (fun ω => w ω y) :=
    fun y => Measurable.ite hmeas measurable_const (hv y)
  have hw : ∀ᵐ ω ∂P, (X i (b+δ*t).toNNReal ω : Measure ℝ) = Paths.densityMeasure (w ω) := by
    have hn : ∀ᵐ ω ∂P, ω ∉ A := ae_iff.mpr (by simpa using hnull)
    filter_upwards [he,hn] with ω h h' using by simpa only [w,h',ite_false] using h.2
  exact ⟨w,(measurable_uncurry_of_continuous_of_measurable (u := fun y ω => w ω y)
    hc hm).comp measurable_swap,hq.ae_le hw,sc t ht w hm (hw.mono fun ω h => ⟨hc ω,h⟩)⟩

#print axioms pair_residual
end SHEUnified.K3.Version