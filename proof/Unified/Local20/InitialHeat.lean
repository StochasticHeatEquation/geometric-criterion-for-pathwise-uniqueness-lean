import Unified.Local20.RestrictHeat
import Unified.ConvPair
import Unified.RenewPathsAdapted
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Random finite-measure starts on the original probability space.
Only finite mean mass is used for the L¹(Ω; L²) bound. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

private theorem section_cont {E : Type*} [TopologicalSpace E] (f : ℝ≥0 → ℝ → E)
    (h : Continuous (Function.uncurry f)) : Continuous (f 0) :=
  h.comp ((continuous_const (y := (0:ℝ≥0))).prodMk continuous_id)

theorem init_measurable : Measurable (Conv.init 1) := by
  let K : Kernel (FiniteMeasure ℝ) ℝ := ⟨fun μ => μ.toMeasure,measurable_subtypeVal⟩
  have hc : Continuous (Conv.atom 1 0) :=
    section_cont (Conv.atom 1) (Conv.continuous_atom 1)
  exact (hc.stronglyMeasurable.integral_kernel (κ := K)).measurable

theorem init_integrable {ξ : Ω → FiniteMeasure ℝ} (hm : Measurable ξ)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P) :
    Integrable (fun ω => Conv.init 1 (ξ ω)) P := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd 1
  refine (hi.const_mul C).mono' (init_measurable.comp hm).aestronglyMeasurable ?_
  filter_upwards with ω
  have h := norm_integral_le_of_norm_le_const (μ := (ξ ω).toMeasure) (f := Conv.atom 1 0)
    (ae_of_all _ (hC 0))
  simpa only [Conv.init,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] using h

theorem init_slab (μ : FiniteMeasure ℝ) :
    Conv.init 1 μ =ᵐ[slab] fun p => HeatStart.evolve μ p.1 p.2 := by
  rw [slab_eq]
  simpa only [Clock.spaceTime,NNReal.coe_one] using Conv.init_ae 1 μ

theorem init_weighted (μ : FiniteMeasure ℝ) :
    restrictHeat (Conv.init 1 μ) =ᵐ[slab] fun p => weight p * HeatStart.evolve μ p.1 p.2 := by
  filter_upwards [restrictHeat_ae (Conv.init 1 μ),init_slab μ] with p ha hb
  rw [ha]
  exact congrArg (weight p * ·) hb

theorem stopped_init [F.IsComplete P] {τ : Ω → ℝ≥0} {X : ℝ≥0 → Ω → FiniteMeasure ℝ}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (hX : Adapted F X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : Integrable (fun ω => ((X (τ ω) ω).mass : ℝ)) P) :
    Measurable[Shift.filtration hτ 0] (fun ω => Conv.init 1 (X (τ ω) ω)) ∧
    Integrable (fun ω => Conv.init 1 (X (τ ω) ω)) P := by
  have hm : Measurable[Shift.filtration hτ 0] (fun ω => X (τ ω) ω) := by
    rw [Shift.zero]
    exact Shift.read_stopping hτ hX hc
  exact ⟨init_measurable.comp hm,init_integrable (hm.mono ((Shift.filtration hτ).le _) le_rfl) hi⟩

end Unified.Local20

#check Unified.Local20.stopped_init
#print axioms Unified.Local20.stopped_init
#print axioms Unified.Local20.init_weighted
