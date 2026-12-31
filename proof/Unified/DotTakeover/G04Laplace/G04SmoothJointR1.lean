import Unified.DotTakeover.G04Laplace.G04SmoothR3
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 600000
namespace G04.Dual.Smooth

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Jointly measurable parameterized tests integrated against the actual
finite-measure-valued random state, with no uniform mass bound required. -/
theorem finiteKernel_lintegral_meas (M : Ω → FiniteMeasure ℝ) (hM : Measurable M)
    (g : Ω × ℝ → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun ω => ∫⁻ x, g (ω,x) ∂(M ω).toMeasure) := by
  let κ : Kernel Ω ℝ := ⟨fun ω => (M ω).toMeasure,measurable_subtypeVal.comp hM⟩
  have hκ (ω : Ω) : IsFiniteMeasure (κ ω) := by
    change IsFiniteMeasure (M ω).toMeasure
    infer_instance
  let Q := SimpleFunc.eapprox g
  have he (p) : (⨆ n, Q n p) = g p := SimpleFunc.iSup_eapprox_apply hg p
  have hE (z : Ω) :
      (∫⁻ x, g (z,x) ∂κ z) = ⨆ n, ∫⁻ x, Q n (z,x) ∂κ z := by
    simp_rw [← he]
    rw [lintegral_iSup]
    · exact fun n => (Q n).measurable.comp measurable_prodMk_left
    · exact fun i j hij x => SimpleFunc.monotone_eapprox g hij _
  have hm (n : ℕ) : Measurable (fun z => ∫⁻ x, Q n (z,x) ∂κ z) := by
    refine SimpleFunc.induction
      (motive:=fun u => Measurable (fun z => ∫⁻ x, u (z,x) ∂κ z)) ?_ ?_ (Q n)
    · intro c U hU
      simp only [SimpleFunc.const_zero,SimpleFunc.coe_piecewise,SimpleFunc.coe_const,
        FunLike.coe_zero,Set.piecewise_eq_indicator]
      change Measurable (fun z => ∫⁻ x, U.indicator (fun _ => c) (z,x) ∂κ z)
      have heq : (fun z => ∫⁻ x, U.indicator (fun _ => c) (z,x) ∂κ z) =
          fun z => c * κ z (Prod.mk z ⁻¹' U) := by
        funext z
        exact lintegral_indicator_const_comp (show Measurable (Prod.mk z : ℝ → _) from measurable_prodMk_left) hU c
      rw [heq]
      exact Measurable.const_mul (Kernel.measurable_kernel_prodMk_left_of_finite (κ:=κ) hU hκ) c
    · intro g₁ g₂ _ hm₁ hm₂
      simp only [FunLike.coe_add,Pi.add_apply]
      have heq : (fun z => ∫⁻ x, g₁ (z,x) + g₂ (z,x) ∂κ z) =
          (fun z => ∫⁻ x, g₁ (z,x) ∂κ z) + fun z => ∫⁻ x, g₂ (z,x) ∂κ z := by
        funext z
        have hmz : Measurable (fun x : ℝ => g₁ (z,x)) := g₁.measurable.comp measurable_prodMk_left
        exact lintegral_add_left hmz _
      rw [heq]
      exact hm₁.add hm₂
  change Measurable (fun z => ∫⁻ x, g (z,x) ∂κ z)
  simp_rw [hE]
  exact Measurable.iSup hm

theorem pair_joint_meas : Measurable (fun z : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) =>
    pair z.1 z.2.1 z.2.2) := by
  let g (p : (ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ)) × ℝ) :=
    ENNReal.ofReal (HeatStart.evolve p.1.2.2 p.1.1 p.2)
  have hm : Measurable g :=
    (Absorption.joint_heat.comp (measurable_fst.snd.snd.prodMk
      (measurable_fst.fst.prodMk measurable_snd))).ennreal_ofReal
  have hi := finiteKernel_lintegral_meas (fun z : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => z.2.1)
    measurable_snd.fst g hm
  have he : (fun z : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => pair z.1 z.2.1 z.2.2) =
      fun z => (∫⁻ x, g (z,x) ∂z.2.1.toMeasure).toReal := by
    funext z
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (HeatStart.nonneg _ _))
      ((Absorption.joint_heat.sectionMeas z.2.2).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [he]
  exact hi.ennreal_toReal

end G04.Dual.Smooth
#print axioms G04.Dual.Smooth.finiteKernel_lintegral_meas
#print axioms G04.Dual.Smooth.pair_joint_meas
