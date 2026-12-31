import Unified.PoissonPredictable
import Unified.Conditional

/-! Bochner integration of parametrized L² elements. Testing on finite sets
works also on the infinite marked intensity measure. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Parametric

variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure A} {ν : Measure Z} {X : Z → Lp ℝ 2 μ} {V : Z × A → ℝ}

theorem joint [IsProbabilityMeasure μ] (h : StronglyMeasurable X) :
    ∃ V : Z × A → ℝ, Measurable V ∧ ∀ z, (fun x ↦ V (z,x)) =ᵐ[μ] X z := by
  let i : Lp ℝ 2 μ → Lp ℝ 1 μ := fun f ↦ ((Lp.memLp f).mono_exponent one_le_two).toLp _
  have he (f : Lp ℝ 2 μ) : (i f : A → ℝ) =ᵐ[μ] f :=
    ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp
  have hc : Continuous i := by
    refine LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_)
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,Lp.norm_def,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    rw [eLpNorm_congr_ae (((Lp.coeFn_sub (i f) (i g)).trans
      ((he f).sub (he g))).trans (Lp.coeFn_sub f g).symm)]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  obtain ⟨V,hm,hV⟩ := Conditional.jointVersion μ (hc.comp_stronglyMeasurable h)
  exact ⟨V,hm,fun z ↦ (hV z).trans (he _)⟩

theorem on_finite {s : Set A} (hs : μ s < ∞) (f : Lp ℝ 2 μ) :
    IntegrableOn (fun x ↦ f x) s μ := by
  let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs⟩
  exact ((Lp.memLp f).restrict s).integrable one_le_two

theorem integrable_restrict [SigmaFinite μ] (h : Integrable X ν) (hm : Measurable V)
    (he : ∀ z, (fun x ↦ V (z,x)) =ᵐ[μ] X z) {s : Set A}
    (hs : MeasurableSet s) (hs' : μ s < ∞) :
    Integrable V (ν.prod (μ.restrict s)) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun z ↦ (on_finite hs' (X z)).congr (ae_restrict_of_ae (he z).symm),?_⟩
  let k : Lp ℝ 2 μ := indicatorConstLp 2 hs hs'.ne 1
  refine (h.norm.const_mul ‖k‖).mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with z
  let f := (Lp.memLp (X z)).norm.toLp _
  have he' : (fun x ↦ ‖V (z,x)‖) =ᵐ[μ] f :=
    ((he z).fun_comp norm).trans (Lp.memLp (X z)).norm.coeFn_toLp.symm
  have hf : ‖f‖ = ‖X z‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (X z)), ← Lp.norm_def]
  rw [integral_congr_ae (ae_restrict_of_ae he'), ← L2.inner_indicatorConstLp_one hs hs'.ne]
  exact (norm_inner_le_norm k f).trans_eq (by rw [hf])

theorem integral_ae [SigmaFinite μ] [SFinite ν] (h : Integrable X ν) (hm : Measurable V)
    (he : ∀ z, (fun x ↦ V (z,x)) =ᵐ[μ] X z) :
    (fun x ↦ ∫ z, V (z,x) ∂ν) =ᵐ[μ] ⇑(∫ z, X z ∂ν) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun s hs hs' ↦ (integrable_restrict h hm he hs hs').integral_prod_right
  · exact fun s _ hs ↦ on_finite hs _
  intro s hs hs'
  rw [← integral_integral_swap (f := fun z x ↦ V (z,x)) (integrable_restrict h hm he hs hs'),
    ← L2.inner_indicatorConstLp_one hs hs'.ne, ← integral_inner h]
  apply integral_congr_ae
  filter_upwards with z
  rw [L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae (he z))
end Unified.Parametric
