import Unified.DotTakeover.G04Laplace.G04SmoothR3
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Smooth

variable {A B I : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [SecondCountableTopology A] [TopologicalSpace.PseudoMetrizableSpace A] [Nonempty A]
    [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    [SecondCountableTopology B] [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]

/-- Finite products are exactly the respective mass product times the
actual product of normalized probability measures, also for zero mass. -/
theorem finite_prod_scale (μ : FiniteMeasure A) (ν : FiniteMeasure B) :
    μ.prod ν = (μ.mass*ν.mass) • (μ.normalize.prod ν.normalize).toFiniteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  change μ.toMeasure.prod ν.toMeasure = (μ.mass*ν.mass) •
    (μ.normalize.toMeasure.prod ν.normalize.toMeasure)
  have hμ : μ.toMeasure = μ.mass • μ.normalize.toMeasure :=
    congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize
  have hν : ν.toMeasure = ν.mass • ν.normalize.toMeasure :=
    congrArg FiniteMeasure.toMeasure ν.self_eq_mass_smul_normalize
  nth_rw 1 [hμ,hν]
  rw [Measure.prod_smul_left,Measure.prod_smul_right,mul_smul]

/-- Weak convergence of finite products, with the zero-mass cases
explicitly accounted for, without compact support of either state. -/
theorem finite_prod_tendsto {l : Filter I} {μs : I → FiniteMeasure A} {νs : I → FiniteMeasure B}
    {μ : FiniteMeasure A} {ν : FiniteMeasure B}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun n => (μs n).prod (νs n)) l (𝓝 (μ.prod ν)) := by
  have hm : Tendsto (fun n => ((μs n).prod (νs n)).mass) l (𝓝 (μ.prod ν).mass) := by
    simpa only [FiniteMeasure.mass_prod] using hμ.mass.mul hν.mass
  by_cases hμ0 : μ = 0
  · rw [hμ0,FiniteMeasure.zero_prod] at hm ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hm)
  by_cases hν0 : ν = 0
  · rw [hν0,FiniteMeasure.prod_zero] at hm ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hm)
  have hp := (ProbabilityMeasure.continuous_prod.tendsto
    (μ.normalize,ν.normalize)).comp ((FiniteMeasure.tendsto_normalize_of_tendsto hμ hμ0).prodMk_nhds
      (FiniteMeasure.tendsto_normalize_of_tendsto hν hν0))
  have hpf := (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hp
  rw [FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto] at hpf ⊢
  intro f
  simp_rw [finite_prod_scale,FiniteMeasure.smul_testAgainstNN_apply,smul_eq_mul]
  exact (hμ.mass.mul hν.mass).mul (hpf f)

def dirac (x : ℝ) : FiniteMeasure ℝ := ⟨Measure.dirac x,inferInstance⟩

theorem dirac_cont : Continuous dirac := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  simpa [dirac] using f.continuous

def clippedKernel (c : ℝ) (hc : 0 < c) : ℝ × (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun p => heatKernel (max c p.1) (p.2.1-p.2.2),by
    have hpos (p : ℝ × (ℝ × ℝ)) : 0 < max c p.1 := hc.trans_le (le_max_left _ _)
    simp only [heatKernel,ite_eq_left (hpos _)]
    apply Continuous.mul
    · apply Continuous.inv₀ (by fun_prop)
      intro p
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · apply Real.continuous_exp.comp
      apply Continuous.div₀ (f:=fun p : ℝ × (ℝ × ℝ) => -(p.2.1-p.2.2)^2)
      · fun_prop
      · fun_prop
      · intro p
        exact mul_ne_zero (by norm_num) (hpos p).ne'⟩
    (2*heatKernel c 0) (by
      have hb (p : ℝ × (ℝ × ℝ)) : ‖heatKernel (max c p.1) (p.2.1-p.2.2)‖ ≤ heatKernel c 0 := by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        refine (heatKernel_le_at_zero (hc.trans_le (le_max_left _ _)) _).trans ?_
        simp only [heatKernel,ite_eq_left (hc.trans_le (le_max_left _ _)),ite_eq_left hc,
          zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_left c p.1) (by positivity)))
      intro x y
      change dist (heatKernel (max c x.1) (x.2.1-x.2.2)) (heatKernel (max c y.1) (y.2.1-y.2.2)) ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb x,hb y]))

theorem pair_kernel_integral (μ ν : FiniteMeasure ℝ) {a c : ℝ} (hc : 0 < c) (hca : c ≤ a) :
    pair a μ ν = ∫ z, clippedKernel c hc z ∂(dirac a).prod (μ.prod ν) := by
  have ha := hc.trans_le hca
  have h : Integrable (clippedKernel c hc) ((dirac a).toMeasure.prod (μ.toMeasure.prod ν.toMeasure)) :=
    (clippedKernel c hc).integrable (μ:=((dirac a).toMeasure.prod (μ.toMeasure.prod ν.toMeasure)))
  change pair a μ ν = ∫ z, clippedKernel c hc z ∂((dirac a).toMeasure.prod (μ.toMeasure.prod ν.toMeasure))
  rw [integral_prod _ h]
  change pair a μ ν = ∫ x, (∫ p, clippedKernel c hc (x,p) ∂μ.toMeasure.prod ν.toMeasure) ∂Measure.dirac a
  rw [integral_dirac]
  have he : (fun p : ℝ × ℝ => clippedKernel c hc (a,p)) =
      fun p => heatKernel a (p.1-p.2) := by
    funext p
    change heatKernel (max c a) (p.1-p.2) = _
    rw [max_eq_right hca]
  rw [he]
  have hi : Integrable (fun p : ℝ × ℝ => heatKernel a (p.1-p.2)) (μ.toMeasure.prod ν.toMeasure) := by
    apply Integrable.of_bound (((continuous_heatKernel ha).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable) (heatKernel a 0)
    filter_upwards with p
    change ‖heatKernel a (p.1-p.2)‖ ≤ _
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero ha _
  rw [integral_prod _ hi]
  rfl

theorem pair_tendsto {l : Filter I} {a : I → ℝ} {r : ℝ} (hr : 0 < r)
    {μs νs : I → FiniteMeasure ℝ} {μ ν : FiniteMeasure ℝ}
    (ha : Tendsto a l (𝓝 r)) (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun n => pair (a n) (μs n) (νs n)) l (𝓝 (pair r μ ν)) := by
  have he : ∀ᶠ n in l, (r/2:ℝ) ≤ a n :=
    (ha.eventually (lt_mem_nhds (half_lt_self hr))).mono fun _ hn => hn.le
  have hprod := finite_prod_tendsto (dirac_cont.continuousAt.tendsto.comp ha) (finite_prod_tendsto hμ hν)
  have hp := (FiniteMeasure.continuous_integral (clippedKernel (r/2) (half_pos hr))).continuousAt.tendsto.comp hprod
  have hh : (fun n => ∫ z, clippedKernel (r/2) (half_pos hr) z ∂(dirac (a n)).prod ((μs n).prod (νs n))) =ᶠ[l]
    fun n => pair (a n) (μs n) (νs n) := by
    filter_upwards [he] with n hn
    exact (pair_kernel_integral _ _ (half_pos hr) hn).symm
  rw [pair_kernel_integral μ ν (half_pos hr) (half_lt_self hr).le]
  exact hp.congr' hh

end G04.Dual.Smooth
#print axioms G04.Dual.Smooth.finite_prod_tendsto
#print axioms G04.Dual.Smooth.pair_kernel_integral
#print axioms G04.Dual.Smooth.pair_tendsto
