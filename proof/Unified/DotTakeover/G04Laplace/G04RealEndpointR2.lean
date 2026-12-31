import Unified.DotTakeover.G04Laplace.G04EndpointLimitsR5
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth
variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set Ω} {A : Set E}

theorem bounded_lintegral_real {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsFiniteMeasure μ]
    (f : Ξ → ℝ) (hf : Measurable f) (hb : ∀ ξ, f ξ ∈ Icc (0:ℝ) 1) :
    (∫⁻ ξ, ENNReal.ofReal (f ξ) ∂μ).toReal = ∫ ξ, f ξ ∂μ := by
  have hi : Integrable f μ := Integrable.mono' (integrable_const (1:ℝ)) hf.aestronglyMeasurable
    (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (hb ξ).1]; exact (hb ξ).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ξ => (hb ξ).1),ENNReal.toReal_ofReal (integral_nonneg fun ξ => (hb ξ).1)]

theorem initial_expectation_real (X₀ : Ω → FiniteMeasure ℝ) (hX₀ : Measurable X₀)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-(∫ x, f x ∂(X₀ ω).toMeasure))) ∂P).toReal =
      ∫ ω in B, Real.exp (-(∫ x, f x ∂(X₀ ω).toMeasure)) ∂P := by
  have hm : Measurable (fun ω => ∫ x, f x ∂(X₀ ω).toMeasure) :=
    (SHEClosed.Conditional.pairing_measurable f).comp hX₀
  exact bounded_lintegral_real (P.restrict B) _ hm.neg.exp
    (fun ω => ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))⟩)

theorem stateExpectation_real (X₀ : Ω → FiniteMeasure ℝ) (V₀ : E → FiniteMeasure ℝ)
    (hX₀ : Measurable X₀) (hV₀ : Measurable V₀) {a : ℝ} (ha : 0 < a) :
    (stateExpectation P Q B A a X₀ V₀).toReal =
      ∫ ζ in A, ∫ ω in B, Real.exp (-(∫ x, HeatStart.evolve (X₀ ω) a x ∂(V₀ ζ).toMeasure)) ∂P ∂Q := by
  let g (z : E × Ω) := laplacePair a (X₀ z.2) (V₀ z.1)
  have hg : Measurable g := laplace_read_joint_meas X₀ V₀ hX₀ hV₀ a
  let H (ζ : E) := ∫⁻ ω in B, g (ζ,ω) ∂P
  have hH : Measurable H := hg.lintegral_prod_right' (ν:=P.restrict B)
  have hc (ζ : E) : H ζ ≤ 1 := by
    calc
      _ ≤ ∫⁻ ω in B, (1:ℝ≥0∞) ∂P := lintegral_mono fun ω => laplacePair_le_one _ _ _
      _ ≤ 1 := by rw [lintegral_const,one_mul]; exact ((Measure.le_iff.mp Measure.restrict_le_self) univ MeasurableSet.univ).trans_eq measure_univ
  have hfin (ζ : E) : H ζ ≠ ∞ := ne_top_of_le_ne_top (by simp) (hc ζ)
  have he (ζ : E) : H ζ = ENNReal.ofReal (H ζ).toReal := (ENNReal.ofReal_toReal (hfin ζ)).symm
  have hread : (∫⁻ ζ in A, H ζ ∂Q).toReal = ∫ ζ in A, (H ζ).toReal ∂Q := by
    have hEq : (∫⁻ ζ in A, H ζ ∂Q) = ∫⁻ ζ in A, ENNReal.ofReal (H ζ).toReal ∂Q := lintegral_congr he
    rw [hEq]
    have hb (ζ : E) : (H ζ).toReal ∈ Icc (0:ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_le_toReal (hfin ζ) (by simp)).mpr (hc ζ)⟩
    exact bounded_lintegral_real (Q.restrict A) _ hH.ennreal_toReal hb
  change (∫⁻ ζ in A, H ζ ∂Q).toReal = _
  rw [hread]
  apply integral_congr_ae
  filter_upwards with ζ
  let F (ω : Ω) := Real.exp (-pair a (X₀ ω) (V₀ ζ))
  have hm : Measurable F := by
    have hgm : Measurable (fun ω => g (ζ,ω)) := hg.comp measurable_prodMk_left
    have he' : F = fun ω => (g (ζ,ω)).toReal := by
      funext ω
      exact (ENNReal.toReal_ofReal (Real.exp_nonneg _)).symm
    rw [he']
    exact hgm.ennreal_toReal
  have hF (ω : Ω) : F ω ∈ Icc (0:ℝ) 1 :=
    ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pair_nonneg _ _ _))⟩
  have hr : (H ζ).toReal = ∫ ω in B, F ω ∂P := bounded_lintegral_real (P.restrict B) _ hm hF
  rw [hr]
  apply integral_congr_ae
  filter_upwards with ω
  change Real.exp (-pair a (X₀ ω) (V₀ ζ)) = _
  rw [pair_symm ha,pair]
end G04.Dual.Grid
#print axioms G04.Dual.Grid.bounded_lintegral_real
#print axioms G04.Dual.Grid.initial_expectation_real
#print axioms G04.Dual.Grid.stateExpectation_real
