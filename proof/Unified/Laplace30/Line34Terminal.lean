import Unified.Laplace30.Line34Physical

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Mild Unified.Gaussian
variable {X : Paths.Process Ω} {u : Paths.Field Ω}

/-- Bounded compact truncations, with no spatial integrability required of the test. -/
def test34 (g : ℝ →ᵇ ℝ) (n : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨(fun y => g y * Clock.test n y),
    (g.continuous.mul (Clock.test_smooth n).1.continuous)⟩ (‖g‖ + ‖g‖)
    (fun x y => by
      have hb (t : ℝ) : ‖g t * Clock.test n t‖ ≤ ‖g‖ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (RegularizedBounds.Cutoffs.test_norm n t)).trans
          (g.norm_coe_le_norm _)
      exact (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y)))

theorem test34_bound (g : ℝ →ᵇ ℝ) (n : ℕ) : ‖test34 g n‖ ≤ ‖g‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro y
  change ‖g y * Clock.test n y‖ ≤ ‖g‖
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (RegularizedBounds.Cutoffs.test_norm n y)).trans
    (g.norm_coe_le_norm _)

theorem test34_int (g : ℝ →ᵇ ℝ) (n : ℕ) : Integrable (test34 g n) :=
  (test34 g n).continuous.integrable_of_hasCompactSupport
    (show HasCompactSupport ((g : ℝ → ℝ) * Clock.test n) from (Clock.test_smooth n).2.mul_left)

theorem test34_limit (g : ℝ →ᵇ ℝ) (y : ℝ) :
    Tendsto (fun n => test34 g n y) atTop (𝓝 (g y)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [RegularizedBounds.Cutoffs.test_one y] with n hn
  change g y = g y * Clock.test n y
  rw [hn,mul_one]

theorem test34_heat (g : ℝ →ᵇ ℝ) (t y : ℝ) :
    Tendsto (fun n => Mild.heat (test34 g n) t y) atTop (𝓝 (Mild.heat g t y)) :=
  tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => ((test34 g n).continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun _ =>
      ((test34 g n).norm_coe_le_norm _).trans (test34_bound g n))
    (ae_of_all _ fun _ => test34_limit g _)

theorem test34_pair (g : ℝ →ᵇ ℝ) (ν : FiniteMeasure ℝ) (t : ℝ) :
    Tendsto (fun n => pair ν (Mild.heat (test34 g n) t)) atTop (𝓝 (pair ν (Mild.heat g t))) :=
  tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => ((Mild.heat_cont (test34 g n)).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun _ =>
      (Mild.heat_bound _ _ _).trans (test34_bound g n)) (ae_of_all _ (test34_heat g t))

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem terminal_bcf {J : Mild.Test → Ω → ℝ} (op : Mild.Operator P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = ν)
    (g : ℝ →ᵇ ℝ) :
    ∀ᵐ ω ∂P, pair (X T ω) g = pair ν (Mild.heat g T) + J (Mild.backward T T g) ω := by
  have hl := op.limit (fun n => (backward_good T T (test34 g n)).1)
    (fun n z => (backward_bound T T (test34 g n) z).trans (test34_bound g n))
    (backward_good T T g) (by
      intro z
      by_cases hz : z.1 ∈ Ioc 0 T
      · simpa only [Mild.backward,onTime,indicator_of_mem hz] using
          test34_heat g ((T:ℝ)-z.1) z.2
      simp [Mild.backward,onTime,hz])
  obtain ⟨k,hk,hj⟩ := hl.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr (fun n => op.terminal hc hi (test34 g n) (test34_int g n)),hj]
    with ω he hw
  have ha := (test34_pair g (X T ω) 0).comp hk.tendsto_atTop
  have hb := ((test34_pair g ν T).comp hk.tendsto_atTop).add hw
  simp only [Function.comp_def,show ∀ f : ℝ →ᵇ ℝ, Mild.heat f 0 = f from
    fun f => funext (Mild.heat_zero f)] at ha
  exact tendsto_nhds_unique ha (hb.congr' (Eventually.of_forall fun n => (he (k n)).symm))

/-- Full-noise terminal read for the physical solution at the given positive time. -/
theorem original_terminal (x : SchemePath (.marked D) b.scheme γ ν X u)
    (ht : 0 < T) (g : ℝ →ᵇ ℝ) :
    ∃ I, Compensated D (timeMarkField 1 (SHEClosed.Actual.amplitude b.scheme γ u)
      (Mild.backward T T g)) I ∧
      ∀ᵐ ω ∂P, pair (X T ω) g =
        (∫ y, ∫ z, heatKernel T (z-y) * g z ∂volume ∂ν) + I T ω := by
  obtain ⟨J,op,hJ⟩ := (Stable.root_input (D:=D) (d:=b.scheme)
    (γ:=γ) (μ:=ν) (X:=X) (u:=u) ⟨x.data,x.equation⟩).operator T
  obtain ⟨I,hI,he⟩ := hJ _ (backward_good T T g)
  refine ⟨I,hI,?_⟩
  filter_upwards [terminal_bcf op x.data.cadlag x.data.initial g,he] with ω hx hw
  rw [hx,hw]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y => (HeatStart.kernel_scaling g
    (show 0 < (T:ℝ) by exact_mod_cast ht) y).symm)

end Unified.Laplace30.DualOrder.Line34
end
