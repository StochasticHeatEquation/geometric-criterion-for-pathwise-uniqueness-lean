import Actual.RawLimit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open TopologicalSpace ProbabilityTheory
variable {U E : Type*} [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] {G : Ω → U}

/-- Approximate an arbitrary event weight against *every* bounded observable
of G by one continuous multiplier on the range space. -/
theorem event_weight (P : Measure Ω) [IsProbabilityMeasure P] (hg : Measurable G)
    {A : Set Ω} (ha : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : U →ᵇ ℝ, ∀ (f : U → ℝ), Measurable f → ∀ M : ℝ, 0 ≤ M → (∀ x, ‖f x‖ ≤ M) →
      |(∫ ω in A, f (G ω) ∂P) - ∫ ω, h (G ω) * f (G ω) ∂P| ≤ ε * M := by
  let W := A.indicator (fun _ => (1:ℝ))
  have hw : Integrable W P := (integrable_const _).indicator ha
  let J := MeasurableSpace.comap G inferInstance
  let : MeasurableSpace Ω := m
  have hj : J ≤ m := hg.comap_le
  have hm : StronglyMeasurable[J] (P[W|J]) := stronglyMeasurable_condExp
  obtain ⟨u,hu,he⟩ := StronglyMeasurable.exists_eq_measurable_comp (f:=G) hm
  have hi : Integrable u (P.map G) :=
    (integrable_map_measure hu.aestronglyMeasurable hg.aemeasurable).mpr (he ▸ integrable_condExp)
  obtain ⟨h,hh,hhi⟩ := hi.exists_boundedContinuous_integral_sub_le hε
  refine ⟨h,?_⟩
  intro f hf M hM hb
  have hf' : StronglyMeasurable[J] (f ∘ G) :=
    (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hm' := (hf.comp hg).aestronglyMeasurable (μ:=P)
  have hb' : ∀ᵐ ω ∂P, ‖(f ∘ G) ω‖ ≤ M := ae_of_all _ fun ω => hb _
  have he' : (∫ ω in A, f (G ω) ∂P) = ∫ ω, u (G ω) * f (G ω) ∂P := by
    have heq : (W * (f ∘ G)) = A.indicator (f ∘ G) := by
      funext ω
      by_cases hω : ω ∈ A <;> simp [W,hω]
    have ht := condExp_mul_of_stronglyMeasurable_right hf' (hw.mul_bdd hm' hb') hw
    have he'' := (integral_condExp (f:=W * (f ∘ G)) (μ:=P) hj).symm.trans (integral_congr_ae ht)
    rw [heq,integral_indicator ha,he] at he''
    exact he''
  have h1 := hi.comp_measurable hg
  have h2 := hhi.comp_measurable hg
  erw [he',← integral_sub (h1.mul_bdd hm' hb') (h2.mul_bdd hm' hb'),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hs : (∫ ω, ‖u (G ω) - h (G ω)‖ ∂P) ≤ ε := by
    erw [integral_map hg.aemeasurable (hi.sub hhi).norm.aestronglyMeasurable] at hh
    exact hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hM)
  rw [← integral_mul_const]
  apply integral_mono (((h1.mul_bdd hm' hb').sub (h2.mul_bdd hm' hb')).norm)
    ((h1.sub h2).norm.mul_const M)
  intro ω
  dsimp only [Function.comp_apply,Pi.sub_apply]
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

end SHEClosed.Actual.Tight
