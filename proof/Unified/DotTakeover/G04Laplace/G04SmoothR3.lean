import Unified.DotTakeover.G04Laplace.G04WeightedArcR3
import Unified.FlowMeasurable
import Mathlib.Probability.Kernel.MeasurableLIntegral
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Smooth

theorem heat_bound (ν : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ‖HeatStart.evolve ν h x‖ ≤ heatKernel h 0 * (ν.mass:ℝ) :=
  Clock.pairing_bound (fun y => by
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero hh _) ν

/-- A genuine nonnegative bounded-continuous and integrable heat-smoothed
finite state, at a strictly positive lag. -/
def test (ν : FiniteMeasure ℝ) (h : ℝ) (hh : 0 < h) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨HeatStart.evolve ν h,(Mild.evolve_bounded ν hh).1⟩
    (2*(heatKernel h 0 * (ν.mass:ℝ))) (by
    intro x y
    change dist (HeatStart.evolve ν h x) (HeatStart.evolve ν h y) ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [heat_bound ν hh x,heat_bound ν hh y]))

theorem test_nonneg (ν : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ test ν h hh x := HeatStart.nonneg _ _ _

theorem test_integrable (ν : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (test ν h hh) := HeatStart.integrable ν hh

theorem test_norm (ν : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) :
    ‖test ν h hh‖ ≤ heatKernel h 0 * (ν.mass:ℝ) :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (heat_bound ν hh)

theorem heat_test (ν : FiniteMeasure ℝ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (x : ℝ) :
    Mild.heat (test ν h hh) a x = HeatStart.evolve ν (a+h) x := by
  rw [← ArcTest.kernel_bcf _ ha]
  unfold ArcTest.Kt
  change (∫ y, heatKernel a (y-x) * HeatStart.evolve ν h y) = _
  simp_rw [show ∀ y : ℝ, heatKernel a (y-x) = heatKernel a (x-y) from fun y => by
    rw [← neg_sub x y,heatKernel_neg]]
  exact HeatStart.semigroup ν ha hh x

def pair (h : ℝ) (μ ν : FiniteMeasure ℝ) : ℝ :=
    ∫ x, HeatStart.evolve ν h x ∂μ.toMeasure

theorem pair_symm {h : ℝ} (hh : 0 < h) (μ ν : FiniteMeasure ℝ) :
    pair h μ ν = pair h ν μ := by
  have hsym (x y : ℝ) : heatKernel h (x-y) = heatKernel h (y-x) := by
    rw [← neg_sub y x,heatKernel_neg]
  have hi : Integrable (fun p : ℝ × ℝ => heatKernel h (p.1-p.2)) (μ.toMeasure.prod ν.toMeasure) := by
    apply Integrable.of_bound (((continuous_heatKernel hh).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable) (heatKernel h 0)
    filter_upwards with p
    change ‖heatKernel h (p.1-p.2)‖ ≤ heatKernel h 0
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero hh _
  unfold pair HeatStart.evolve
  rw [integral_integral_swap hi]
  simp_rw [hsym]

theorem pair_nonneg (h : ℝ) (μ ν : FiniteMeasure ℝ) : 0 ≤ pair h μ ν :=
  integral_nonneg (HeatStart.nonneg _ _)

theorem pair_fixed_cont {h : ℝ} (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    Continuous (fun μ : FiniteMeasure ℝ => pair h μ ν) :=
  FiniteMeasure.continuous_integral (test ν h hh)

theorem pair_meas {h : ℝ} (hh : 0 < h) : Measurable (fun z : FiniteMeasure ℝ × FiniteMeasure ℝ =>
    pair h z.1 z.2) := by
  let κ : Kernel (FiniteMeasure ℝ × FiniteMeasure ℝ) ℝ :=
    ⟨fun z => z.1.toMeasure,measurable_subtypeVal.comp measurable_fst⟩
  have hκ (z : FiniteMeasure ℝ × FiniteMeasure ℝ) : IsFiniteMeasure (κ z) := by
    change IsFiniteMeasure z.1.toMeasure
    infer_instance
  let g (p : (FiniteMeasure ℝ × FiniteMeasure ℝ) × ℝ) := ENNReal.ofReal (HeatStart.evolve p.1.2 h p.2)
  have hg : Measurable g :=
    (Absorption.joint_heat.comp (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal
  let Q := SimpleFunc.eapprox g
  have he (p) : (⨆ n, Q n p) = g p := SimpleFunc.iSup_eapprox_apply hg p
  have hE (z : FiniteMeasure ℝ × FiniteMeasure ℝ) :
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
        FunLike.coe_zero,Set.piecewise_eq_indicator,Function.const]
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
  have hhg : Measurable (fun z => ∫⁻ x, g (z,x) ∂κ z) := by
    simp_rw [hE]
    exact Measurable.iSup hm
  convert hhg.ennreal_toReal using 1
  funext z
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (HeatStart.nonneg _ _))
    (test z.2 h hh).continuous.aestronglyMeasurable

theorem heat_pair (μ ν : FiniteMeasure ℝ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    Gaussian.pair μ (Mild.heat (test ν h hh) a) = pair (a+h) μ ν := by
  unfold Gaussian.pair pair
  simp_rw [heat_test ν hh ha]

theorem weightedPair_test (μ ν : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h)
    (R : ℝ) (s : ℝ≥0) (hs : (s:ℝ) < R) :
    ArcTest.weightedPair R (test ν h hh) μ s = pair (R-s+h) μ ν :=
  heat_pair μ ν hh (sub_pos.mpr hs)

end G04.Dual.Smooth
#print axioms G04.Dual.Smooth.test_integrable
#print axioms G04.Dual.Smooth.test_norm
#print axioms G04.Dual.Smooth.heat_test
#print axioms G04.Dual.Smooth.pair_symm
#print axioms G04.Dual.Smooth.pair_meas
#print axioms G04.Dual.Smooth.weightedPair_test
