import G19Weighted
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open TopologicalSpace
open scoped ProbabilityTheory
variable {Ω Λ E T : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
  [MeasurableSpace E] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {Y : Ω → E} {V : ℕ → Ω → T} {Z : Λ → T} {p : Λ → Ω}

variable [TopologicalSpace E] [BorelSpace E] [MetrizableSpace E] [SecondCountableTopology E]
  [TopologicalSpace T] [BorelSpace T] [MetrizableSpace T] [SecondCountableTopology T]

def EventConvergence (P : Measure Ω) (V : ℕ → Ω → T) (Q : Measure Λ) (p : Λ → Ω)
    (Z : Λ → T) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → ∀ g : T →ᵇ ℝ,
    Tendsto (fun n => ∫ w in A, g (V n w) ∂P) atTop (𝓝 (∫ w in p ⁻¹' A, g (Z w) ∂Q))

theorem event_limit (hy : Measurable Y) (hv : ∀ n, Measurable (V n))
    (coding : ∀ n, ∃ c : E → T, Measurable c ∧ V n = c ∘ Y)
    {K : Kernel E T} [IsMarkovKernel K]
    (h : TendstoInDistribution (fun n => joinSample Y (V n)) atTop id (fun _ => P)
      (P.map Y ⊗ₘ K)) :
    EventConvergence P V (P ⊗ₘ K.comap Y hy) Prod.fst Prod.snd := by
  intro A hA g
  let ν := P.map Y
  let μ := (P.restrict A).map Y
  have ac : μ ≪ ν := Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hy)
  let r := μ.rnDeriv ν
  let f := fun y => (r y).toReal
  have mr : Measurable r := Measure.measurable_rnDeriv _ _
  have mf : Measurable f := mr.ennreal_toReal
  have hr : ∀ᵐ y ∂ν, r y < ∞ := Measure.rnDeriv_lt_top μ ν
  have hi : Integrable f ν := (integrable_toReal_iff mr.aemeasurable (hr.mono fun _ e => e.ne)).mpr
    ((Measure.lintegral_rnDeriv ac).trans_ne (measure_ne_top _ _))
  have weight (a : E → ℝ) : (∫ y, a y ∂μ) = ∫ y, f y * a y ∂ν := by
    exact (congrArg (fun ρ => ∫ y, a y ∂ρ) (Measure.withDensity_rnDeriv_eq μ ν ac).symm).trans
      (integral_withDensity_eq_integral_toReal_smul mr hr a)
  have pre (n : ℕ) : (∫ w in A, g (V n w) ∂P) =
      ∫ z, f z.1 * g z.2 ∂P.map (joinSample Y (V n)) := by
    obtain ⟨c,hc,e⟩ := coding n
    have a : Measurable (fun z : E × T => f z.1 * g z.2) :=
      (mf.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)
    rw [integral_map (show Measurable (joinSample Y (V n)) from
      hy.prodMk (hv n)).aemeasurable a.aestronglyMeasurable]
    have b := weight (g ∘ c)
    unfold μ ν at b
    rw [integral_map hy.aemeasurable (g.continuous.measurable.comp hc).aestronglyMeasurable,
      integral_map (f:=fun y => f y * (g ∘ c) y) hy.aemeasurable (mf.mul (g.continuous.measurable.comp hc)).aestronglyMeasurable] at b
    rw [e]
    exact b
  have post : (∫ z in Prod.fst ⁻¹' A, g z.2 ∂P ⊗ₘ K.comap Y hy) =
      ∫ z, f z.1 * g z.2 ∂ν ⊗ₘ K := by
    have hg : Measurable (fun z : E × T => g z.2) := g.continuous.measurable.comp measurable_snd
    have gi : Integrable (fun z : E × T => g z.2) (μ ⊗ₘ K) :=
      (g.compContinuous ⟨Prod.snd,continuous_snd⟩).integrable _
    have e : (∫ z, g z.2 ∂μ ⊗ₘ K) = ∫ z, f z.1 * g z.2 ∂ν ⊗ₘ K := by
      rw [Measure.integral_compProd gi,Measure.integral_compProd
        (cost_integrable (Measure.fst_compProd ν K) hi g)]
      simp_rw [integral_const_mul]
      exact weight _
    rw [restrict_kernel_law P _ hA]
    refine Eq.trans ?_ e
    unfold μ
    rw [← comap_kernel_law _ hy K,integral_map (hy.prodMap measurable_id).aemeasurable
      hg.aestronglyMeasurable]
    rfl
  simp_rw [pre,post]
  exact weighted_limit hy hv h hi g

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.EventConvergence
#print axioms SHEUnified.Group19.Triangle.EventConvergence
#check @SHEUnified.Group19.Triangle.event_limit
#print axioms SHEUnified.Group19.Triangle.event_limit

